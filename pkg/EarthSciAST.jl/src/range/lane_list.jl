# range/lane_list.jl — one lane of a lane program as a list of operations.
#
# A lane program's build holds each equation as a loop over cells. For a lane
# those loops have fixed bounds, so what one lane computes is a fixed list: the
# operations of every cell it owns, in the order the build's stages run them.
# This file writes that list by evaluating the build's own kernels, folds and
# nests (never their emitted code) with each run-time value named by the entry
# that computes it. The passes over the list and the code made from it are in
# lane_function.jl.
#
# What an entry reads is a literal or another entry. Three kinds of value never
# become an entry, because the build knows them:
#   * a literal: a loop counter, a constant array's element at a known place;
#   * `_LaneAt(a, c)`: a number that is `a` at the first lane and grows by `c`
#     per lane (a lane's own position), which only addresses memory;
#   * `_KnownArg`, inside a referenced body: a value the call's literal
#     arguments fix.
#
# A REFERENCED BODY STAYS A FUNCTION. A template call is an entry, never its
# body's operations. The body is listed once per set of decisions its literal
# arguments make (`_LaneBody.demands`: which operand a selection with a known
# condition takes, how long a loop with known bounds is), as Julia compiles a
# method per binding; every other literal argument, and every value the body
# computes from literal arguments alone, is passed to it. An element a body
# reads of an array it was given is read by the caller and passed too.
#
# FAULTS (esm-spec §4.3.3). A selection is an entry that picks one of two
# computed values, so both operands are computed for every lane. A read at a
# place found at run time uses a place inside the array when its own is
# outside, and the list holds a flag for it: the place is outside its axis AND
# every selection around the read picks the operand it is in. The flag of a
# lane is the `or` of them. It is set exactly when the lane's evaluation takes
# an out-of-range read; the call then runs the program's ordinary sections,
# which raise the error (lane_function.jl). An operation that may raise by
# itself (`asin` outside its domain) has no such flag: a program that holds one
# has no list.

# The list ends here whatever it holds: a program past this many entries
# before pruning has no list, so its build does not spend time on one it
# would not use.
const _LANE_LIST_MAX = 100_000

struct _ListRef
    id::Int
end
struct _LaneAt
    a::Int
    c::Int
end
struct _KnownArg
    v::Any
    at::Int          # its place on the frame's tape
end

# One entry. `kind`:
#   :fn       `f(a...)`                     :select   `a[1] ? a[2] : a[3]`
#   :and :or :not   of Bools                :truth    1.0 or 0.0 from a Bool
#   :state    `u[f[1] + l*f[2]]`            :kept     the observed buffer, the same
#   :live     `f[1][f[2] + l*f[3]]`         :param :time
#   :gather   `f[1][a[1] + f[2] + l*f[3]]`, a live array (`f[4]`) or a constant one
#   :arg      argument `f` of the body      :call     body `f[1]` at `a...`; `f[2]` the reference
#   :fault    whether the call `a[1]` takes an out-of-range read
#   :out      result `f` of the call `a[1]` (a body with several results)
# with `l` the lane's number from 0. `T` is the type of its value.
struct _ListEntry
    kind::Symbol
    f::Any
    a::Vector{Any}
    T::DataType
end

mutable struct _LaneBody
    id::Int
    target::Any
    entries::Vector{_ListEntry}
    outs::Vector{Any}
    fault::Any                                 # false, or the entry that says so
    tape::Vector{Tuple{Any, Vector{Any}}}
    demands::Vector{Tuple{Int, Any}}
    recipe::Vector{Any}                        # per argument, what the caller passes
end

mutable struct _ListFrame
    entries::Vector{_ListEntry}
    target::Any                                # `nothing` for the lane itself
    args::Vector{Any}
    arrays::Vector{Any}
    tape::Vector{Tuple{Any, Vector{Any}}}
    tapeid::Dict{Any, Int}
    demands::Vector{Tuple{Int, Any}}
    recipe::Vector{Any}
    passed::Dict{Any, _ListRef}
    guards::Vector{Any}
    fault::Any
    nfault::Int
    up::Union{Nothing, _ListFrame}
end
_ListFrame(target, args, arrays, up) = _ListFrame(
    _ListEntry[], target, args, arrays, Tuple{Any, Vector{Any}}[], Dict{Any, Int}(),
    Tuple{Int, Any}[], Any[], Dict{Any, _ListRef}(), Any[], false, 0, up
)

mutable struct _ListBuild
    spec::_LaneSpec
    C::Int
    lanemap::Vector{Int32}                     # the lane of each slot
    nst::Int
    top::_ListFrame
    stored::Dict{Int, Tuple{Any, Int}}         # observed slot of lane 1 => value, slots per lane
    du::Dict{Int, Tuple{Any, Int}}
    owned::BitSet                              # the observed slots the list computes
    bodies::Dict{Any, Vector{_LaneBody}}
    nbodies::Int
    count::Int
    loops::IdDict{Any, Any}                    # loop counter => its value
end

# Why a program has no list: it keeps its sections as they are.
struct _NoLaneList <: EarthSciASTError
    why::Symbol
    detail::String
end
@noinline _no_list(why::Symbol, detail = "") = throw(_NoLaneList(why, detail))

# ---- Values -------------------------------------------------------------------

_list_type(x::_ListRef, fr) = fr.entries[x.id].T
_list_type(x::_KnownArg, fr) = typeof(x.v)
_list_type(x, fr) = typeof(x)
_list_val(x::_KnownArg) = x.v
_list_val(x) = x

function _list_push!(b::_ListBuild, fr::_ListFrame, kind::Symbol, f, a::Vector{Any}, T::DataType)
    (b.count += 1) > _LANE_LIST_MAX && _no_list(:list_too_long)
    push!(fr.entries, _ListEntry(kind, f, a, T))
    return _ListRef(length(fr.entries))
end

# What tells two values apart, by bits: a number is equal to itself only.
struct _ListKey
    kind::Symbol
    bits::UInt64
    more::Int
end
_list_key(x::_ListRef) = _ListKey(:entry, x.id % UInt64, 0)
_list_key(x::_KnownArg) = _ListKey(:known, x.at % UInt64, 0)
_list_key(x::Float64) = _ListKey(:float, reinterpret(UInt64, x), 0)
_list_key(x::Int) = _ListKey(:int, x % UInt64, 0)
_list_key(x::Bool) = _ListKey(:bool, x % UInt64, 0)
_list_key(x::_LaneAt) = _ListKey(:lane, x.a % UInt64, x.c)
_list_key(x) = _ListKey(:object, objectid(x) % UInt64, 0)
_list_keys(xs::Vector{Any}) = _ListKey[_list_key(x)::_ListKey for x in xs]

# An argument of the body for what the caller passes as `r`.
function _list_passed!(b::_ListBuild, fr::_ListFrame, r, key, T::DataType)
    return get!(fr.passed, key) do
        push!(fr.recipe, r)
        _list_push!(b, fr, :arg, length(fr.recipe), Any[], T)
    end
end

# `x` as an operand of an entry: a value the call's literals fix is passed.
_list_operand!(b, fr, x::_KnownArg) =
    _list_passed!(b, fr, (:known, x.at), (:known, x.at), typeof(x.v))
_list_operand!(b, fr, x::_LaneAt) = _no_list(:lane_number_as_value)
_list_operand!(b, fr, x) = x

# `f` of values the build knows: a literal, or a value on the frame's tape.
function _list_known!(fr::_ListFrame, f, xs::Vector{Any})
    v = try
        _dynamic(f, Any[_list_val(x) for x in xs]...)
    catch err
        err isa _NoLaneList && rethrow()
        _no_list(:constant_operation_raises)
    end
    v isa Union{Float64, Int, Bool} || _no_list(:constant_of_another_type, string(typeof(v)))
    any(x -> x isa _KnownArg, xs) || return v
    return _list_taped!(fr, f, xs, v)
end
function _list_taped!(fr::_ListFrame, f, xs::Vector{Any}, v)
    at = get!(fr.tapeid, (f, _list_keys(xs))) do
        push!(fr.tape, (f, xs))
        length(fr.tape)
    end
    return _KnownArg(v, at)
end

# The value of `x`, which the list's shape depends on.
function _list_demand!(fr::_ListFrame, x)
    x isa _KnownArg || return x
    any(d -> d[1] == x.at, fr.demands) || push!(fr.demands, (x.at, x.v))
    return x.v
end

function _list_fn!(b::_ListBuild, fr::_ListFrame, f, T::DataType, xs...)
    any(x -> x isa _ListRef, xs) || any(x -> x isa _LaneAt, xs) ||
        return _list_known!(fr, f, Any[xs...])
    return _list_push!(b, fr, :fn, f, Any[_list_operand!(b, fr, x) for x in xs], T)
end

function _list_not!(b, fr, x)
    x isa _ListRef || return _list_known!(fr, !, Any[x])
    e = fr.entries[x.id]
    e.kind === :not && return e.a[1]
    return _list_push!(b, fr, :not, nothing, Any[x], Bool)
end
function _list_bool!(b, fr, kind::Symbol, x, y)
    for (p, q) in ((x, y), (y, x))
        p isa Bool && return kind === :and ? (p ? q : false) : (p ? true : q)
    end
    return _list_push!(b, fr, kind, nothing, Any[_list_operand!(b, fr, x), _list_operand!(b, fr, y)], Bool)
end

# A truth value as the evaluators hold it, 1.0 or 0.0, and back.
_list_one(x::Bool) = x ? 1.0 : 0.0
_list_nonzero(x::Float64) = !(x == 0)
_list_truth!(b, fr, x) = x isa _ListRef ? _list_push!(b, fr, :truth, nothing, Any[x], Float64) :
    _list_known!(fr, _list_one, Any[x])
function _list_test!(b, fr, x)
    if x isa _ListRef
        e = fr.entries[x.id]
        e.kind === :truth && return e.a[1]
    end
    return _list_fn!(b, fr, _list_nonzero, Bool, x)
end

# Run `f` with what it reads taken only where the Bool `g` holds.
function _list_where(f, fr::_ListFrame, g)
    push!(fr.guards, g)
    try
        return f()
    finally
        pop!(fr.guards)
    end
end

# The evaluation takes an out-of-range read where `x` holds and the selections
# around it pick its operand.
function _list_fault!(b, fr::_ListFrame, x)
    x === false && return nothing
    for g in fr.guards
        x = _list_bool!(b, fr, :and, x, g)
    end
    fr.fault = _list_bool!(b, fr, :or, fr.fault, x)
    fr.nfault += 1
    return nothing
end

# ---- Memory the lane reads ------------------------------------------------------

# Whether what starts at `first` and steps by `c` names one value per lane.
function _list_lane_step(b::_ListBuild, at::F, c::Int) where {F}
    (c == 0 || b.C <= 1) && return 0
    s = at(1) - at(0)
    for l in 2:(b.C - 1)
        at(l) - at(0) == s * l || _no_list(:uneven_lane_table)
    end
    return s
end

# The element of the slot space at `slot` of lane 1, `c` slots per lane.
function _list_slot!(b::_ListBuild, slot::Int, c::Int)
    slot == 0 && c == 0 && return 0.0
    own = 1 <= slot <= length(b.lanemap) ? Int(b.lanemap[slot]) : 0
    b.C > 1 && (own > 0) != (c != 0) && _no_list(:read_of_one_lane)
    got = get(b.stored, slot, nothing)
    if got !== nothing
        got[2] == c || _no_list(:lane_stride)
        return got[1]
    end
    slot in b.owned && _no_list(:read_before_its_fill)
    return slot <= b.nst ? _list_push!(b, b.top, :state, (slot, c), Any[], Float64) :
        _list_push!(b, b.top, :kept, (slot - b.nst, c), Any[], Float64)
end

# A live buffer's element.
function _list_live!(b::_ListBuild, buf, i::Int, c::Int)
    arr = _dcache_primal(buf)
    arr isa Vector{Float64} || _no_list(:live_array_of_another_shape)
    lane = _range_is_lane_buffer(b.spec, arr)
    b.C > 1 && lane != (c != 0) && _no_list(:live_read_across_lanes)
    1 <= i && i + max(0, c * (b.C - 1)) <= length(arr) || _no_list(:live_read_out_of_range)
    return _list_push!(b, b.top, :live, (arr, i, c), Any[], Float64)
end

# A constant array's element, which has to be every lane's.
function _list_const(b::_ListBuild, arr::Vector{Float64}, i::Int, c::Int)
    v = arr[i]
    if c != 0
        for l in 1:(b.C - 1)
            arr[i + c * l] === v || _no_list(:constant_differs_by_lane)
        end
    end
    return v
end

# ---- Access kernels ---------------------------------------------------------------

# What one cell of a kernel reads through: its output slot, its place on each
# loop axis, and the values its shared sub-trees have.
struct _ListCell
    K::_AccKernel
    slot::Int
    c::Int
    at::Vector{Any}
    shared::IdDict{Any, Vector{Any}}
    memo::_NodeMap{Any}
end

function _list_addr(a::_AccDesc, at::Vector{Any})
    x, c = a.off, 0
    for d in eachindex(at)
        s = d == 1 ? a.s1 : d == 2 ? a.s2 : d == 3 ? a.s3 : d - 3 <= length(a.sx) ? a.sx[d - 3] : 0
        s == 0 && continue
        m = at[d]
        m isa _LaneAt ? (x += (m.a - 1) * s; c += m.c * s) : (x += (m - 1) * s)
    end
    return x, c
end

function _list_access!(b::_ListBuild, cx::_ListCell, a::_AccDesc)
    k = a.kind
    k === _AK_STATE_AFFINE && return _list_slot!(b, cx.slot + a.delta, cx.c)
    k === _AK_STATE_FIXED && return _list_slot!(b, a.idx, 0)
    k === _AK_ARR_FIXED && return _list_live!(b, a.arr, a.idx, 0)
    if k === _AK_LOOP_IDX
        m = cx.at[a.dim]
        return m isa _LaneAt ? m : Float64(m)
    end
    i, c = _list_addr(a, cx.at)
    k === _AK_CONST_BOX && return _list_const(b, a.arr::Vector{Float64}, i, c)
    k === _AK_FORCING_BOX && return _list_live!(b, a.arr, i, c)
    s = _list_lane_step(b, l -> a.conn[i + c * l], c)
    k === _AK_STATE_TBL_BOX && return _list_slot!(b, a.conn[i], s)
    k === _AK_ARR_TBL_BOX && return _list_live!(b, a.arr, a.conn[i], s)
    return _no_list(:unknown_access)
end

# ---- The evaluators' arms, over values of the list ----------------------------------

const _LIST_TOP_KINDS = (_NK_ACCESS, _NK_CACHED, _NK_STATE, _NK_PARAM_GATHER, _NK_PARAM, _NK_TIME, _NK_STATE_GATHER, _NK_AREDUCE)
const _ListCx = Union{Nothing, _ListCell}

_list_reducer(op::Symbol) = op === :+ ? (+) : op === :* ? (*) : op === :max ? _esm_max :
    op === :min ? _esm_min : op === :max_last ? _esm_max_last : op === :min_last ? _esm_min_last :
    op === :or ? _or_combine : _no_list(:unknown_reducer, string(op))

# The value of `nd` in frame `fr`; `memo` holds the sub-trees already listed
# under the same loop counters. One that may raise is listed again under each
# selection it is in, for its flag.
function _list_eval!(b::_ListBuild, fr::_ListFrame, nd::_Node, cx::_ListCx, memo::_NodeMap{Any})
    nd.kind === _NK_LITERAL && return nd.literal
    got = get(memo, nd, nothing)
    got === nothing || return got
    n0 = fr.nfault
    v = _list_node!(b, fr, nd, cx, memo)
    fr.nfault == n0 && (memo[nd] = v)
    return v
end

function _list_node!(b::_ListBuild, fr::_ListFrame, nd::_Node, cx::_ListCx, memo)
    k = nd.kind
    ev(c) = _list_eval!(b, fr, c, cx, memo)
    # A body reads its caller through its arguments only.
    fr.up === nothing || !(k in _LIST_TOP_KINDS) || _no_list(:node_kind, _node_kind_name(k))
    if k === _NK_OP
        return _list_op!(b, fr, nd, ev)
    elseif k === _NK_ACCESS
        return _list_access!(b, cx::_ListCell, (cx::_ListCell).K.acc[nd.idx])
    elseif k === _NK_ARG
        nd.payload === fr.target || _no_list(:argument_of_another_body)
        return fr.args[nd.idx]
    elseif k === _NK_CALL
        return _list_call!(b, fr, nd, ev)
    elseif k === _NK_CONTRACTION
        f = _list_reducer(nd.op)
        s = nd.literal
        for c in nd.children
            s = _list_fn!(b, fr, f, Float64, s, ev(c))
        end
        return s
    elseif k === _NK_CONTRACTION_LOOP
        s = nd.payload::_ContractLoop
        return _list_loop!(b, fr, nd, cx, s.ref, s.lo:s.step:s.hi)
    elseif k === _NK_RAGGED_LOOP
        s = nd.payload::_RaggedLoop
        lo, hi = (_list_bound!(fr, ev(nd.children[i])) for i in 2:3)
        return _list_loop!(b, fr, nd, cx, s.ref, lo:s.step:hi)
    elseif k === _NK_AREDUCE
        return _list_areduce!(b, fr, nd, cx::_ListCell)
    elseif k === _NK_LOOPVAR
        v = get(b.loops, nd.payload, nothing)
        v === nothing && _no_list(:loop_counter_out_of_scope)
        return v isa _LaneAt ? v : Float64(v)
    elseif k === _NK_CONST_GATHER || k === _NK_LIVE_GATHER
        return _list_gather!(b, fr, k === _NK_LIVE_GATHER, nd.payload::_ConstGatherArray, nd.children, ev)
    elseif k === _NK_STATE_GATHER
        return _list_state_gather!(b, fr, nd.payload::_StateGather, 0, nd.children, ev)
    elseif k === _NK_ARG_GATHER
        return _list_arg_gather!(b, fr, nd, ev)
    elseif k === _NK_CACHED
        cx === nothing && _no_list(:cached_scalar_slot)
        vs = get(cx.shared, nd.payload, nothing)
        vs === nothing && _no_list(:foreign_scratch)
        return vs[nd.idx]
    elseif k === _NK_STATE
        return _list_slot!(b, nd.idx, 0)
    elseif k === _NK_PARAM_GATHER
        return _list_live!(b, nd.payload::_GatherBuffer, nd.idx, 0)
    elseif k === _NK_PARAM
        return _list_push!(b, fr, :param, (nd.sym, nd.idx), Any[], Float64)
    elseif k === _NK_TIME
        return _list_push!(b, fr, :time, nothing, Any[], Float64)
    end
    return _no_list(:node_kind, _node_kind_name(k))
end

function _list_bound!(fr::_ListFrame, x)
    v = _list_demand!(fr, x)
    v isa Float64 || _no_list(:loop_bound_at_run_time)
    return round(Int, v)
end

# A fold over one counter: each term under its own memo, since it reads it.
function _list_loop!(b::_ListBuild, fr::_ListFrame, nd::_Node, cx::_ListCx, ref, rng)
    haskey(b.loops, ref) && _no_list(:loop_reentered)
    f = _list_reducer(nd.op)
    s = nd.literal
    try
        for j in rng
            b.loops[ref] = j
            s = _list_fn!(b, fr, f, Float64, s, _list_eval!(b, fr, nd.children[1], cx, _NodeMap{Any}()))
        end
    finally
        delete!(b.loops, ref)
    end
    return s
end

# `_areduce_fold`: the contracted axes follow the output's in the multi-index.
function _list_areduce!(b::_ListBuild, fr::_ListFrame, nd::_Node, cx::_ListCell)
    spec = nd.payload::_AReduceSpec
    f = _list_reducer(nd.op)
    at = copy(cx.at)
    while length(at) < maximum(spec.dims)
        push!(at, 1)
    end
    s = nd.literal
    for js in Iterators.product(spec.ranges...)
        for (d, j) in zip(spec.dims, js)
            at[d] = j
        end
        cell = _ListCell(cx.K, cx.slot, cx.c, copy(at), cx.shared, _NodeMap{Any}())
        s = _list_fn!(b, fr, f, Float64, s, _list_eval!(b, fr, nd.children[1], cell, cell.memo))
    end
    return s
end

# An operator, by its registry row (`_op_arm_body`).
function _list_op!(b::_ListBuild, fr::_ListFrame, nd::_Node, ev::F) where {F}
    row = get(_OP_SYM_INDEX, nd.op, nothing)
    (row === nothing || row.shape === nothing) && _no_list(:unknown_operator, string(nd.op))
    ch = nd.children
    _check_op_arity(nd.op, length(ch))
    sh = row.shape
    fn() = (f = getfield(@__MODULE__, _op_emit_fnsym(row)); _list_total(f) || _no_list(:operation_may_raise, string(nd.op)); f)
    if sh === :fold || sh === :minmax
        s = ev(ch[1])
        sh === :fold && length(ch) == 1 && return s
        f = fn()
        for i in 2:length(ch)
            s = _list_fn!(b, fr, f, Float64, s, ev(ch[i]))
        end
        return s
    elseif sh === :minus
        length(ch) == 1 && return _list_fn!(b, fr, -, Float64, ev(ch[1]))
        s = ev(ch[1])
        for i in 2:length(ch)
            s = _list_fn!(b, fr, -, Float64, s, ev(ch[i]))
        end
        return s
    elseif sh === :negate
        return _list_fn!(b, fr, -, Float64, ev(ch[1]))
    elseif sh === :binary
        x = ev(ch[1])
        return _list_fn!(b, fr, fn(), Float64, x, ev(ch[2]))
    elseif sh === :compare
        x = ev(ch[1])
        return _list_truth!(b, fr, _list_fn!(b, fr, fn(), Bool, x, ev(ch[2])))
    elseif sh === :and || sh === :or
        return _list_truth!(b, fr, _list_chain!(b, fr, sh, ch, 1, ev))
    elseif sh === :not
        return _list_truth!(b, fr, _list_not!(b, fr, _list_test!(b, fr, ev(ch[1]))))
    elseif sh === :select
        g = _list_demand!(fr, _list_test!(b, fr, ev(ch[1])))
        g isa Bool && return ev(ch[g ? 2 : 3])
        x = _list_where(() -> ev(ch[2]), fr, g)
        y = _list_where(() -> ev(ch[3]), fr, _list_not!(b, fr, g))
        return _list_push!(b, fr, :select, nothing, Any[g, _list_operand!(b, fr, x), _list_operand!(b, fr, y)], Float64)
    elseif sh === :unary
        return _list_fn!(b, fr, fn(), Float64, ev(ch[1]))
    elseif sh === :atan
        length(ch) == 1 && return _list_fn!(b, fr, atan, Float64, ev(ch[1]))
        x = ev(ch[1])
        return _list_fn!(b, fr, atan, Float64, x, ev(ch[2]))
    elseif sh === :constant
        return row.value::Float64
    elseif sh === :passthrough
        return ev(ch[1])
    end
    return _no_list(:operator_shape, string(sh))
end

# `and` / `or` from operand `i` on: a later operand is evaluated where the
# earlier ones did not decide.
function _list_chain!(b, fr, sh::Symbol, ch, i::Int, ev::F) where {F}
    x = _list_demand!(fr, _list_test!(b, fr, ev(ch[i])))
    x isa Bool && x == (sh === :or) && return x
    i == length(ch) && return x
    x isa Bool && return _list_chain!(b, fr, sh, ch, i + 1, ev)
    y = _list_where(() -> _list_chain!(b, fr, sh, ch, i + 1, ev), fr, sh === :and ? x : _list_not!(b, fr, x))
    return _list_bool!(b, fr, sh, x, y)
end

# Whether `f` gives a value at every argument. The elementary functions do in
# their IEEE form only (ieee_math.jl).
const _LIST_RAISES = Set{Symbol}(
    (:asin, :acos, :acosh, :atanh, :gamma, :loggamma, :log, :log10, :sqrt, :sin, :cos, :tan, :^)
)
_list_total(f) = !(nameof(f) in _LIST_RAISES)

# ---- Reads at places found at run time ------------------------------------------------

# The integer a subscript names, and whether it lies in `lo:hi`.
_list_sub!(b, fr, x) = x isa _LaneAt ? x : _list_fn!(b, fr, _runtime_sub, Int, x)
_list_inside(i::Int, lo::Int, hi::Int) = lo <= i <= hi
_list_within(i::Int, lo::Int, hi::Int) = ifelse(lo <= i <= hi, i, lo)
_list_place(i::Int, lo::Int, s::Int) = (i - lo) * s
_list_plus(i::Int, j::Int) = i + j

# The place a gather reads from the subscripts `subs`, each already inside its
# axis: `(known part, per lane, run-time part or nothing)`, with what the
# call's literals fix in the run-time part.
function _list_place!(b, fr, subs, los, strides)
    x, c, r = 0, 0, nothing
    for (i, lo, s) in zip(subs, los, strides)
        if i isa Int
            x += (i - lo) * s
        elseif i isa _LaneAt
            x += (i.a - lo) * s
            c += i.c * s
        else
            q = _list_fn!(b, fr, _list_place, Int, i, lo, s)
            r = r === nothing ? q : _list_fn!(b, fr, _list_plus, Int, r, q)
        end
    end
    return x, c, r
end

# A constant or live array at the subscripts `children`, each resolved on its
# own axis (`_const_gather_sub`).
function _list_gather!(b::_ListBuild, fr::_ListFrame, live::Bool, cg::_ConstGatherArray, children, ev::F) where {F}
    subs = Any[]
    for (d, ch) in enumerate(children)
        i = _list_sub!(b, fr, ev(ch))
        n, pol = cg.dims[d], cg.boundary[d]
        if i isa _LaneAt
            (1 <= i.a && i.a + i.c * (b.C - 1) <= n) || _no_list(:lane_subscript_out_of_range)
        elseif n >= 1 && pol === :periodic
            i = _list_fn!(b, fr, mod1, Int, i, n)
        elseif n >= 1 && pol === :clamp
            i = _list_fn!(b, fr, clamp, Int, i, 1, n)
        else
            n >= 1 || _no_list(:read_of_an_empty_array)
            ok = _list_demand!(fr, _list_fn!(b, fr, _list_inside, Bool, i, 1, n))
            if ok !== true
                _list_fault!(b, fr, _list_not!(b, fr, ok))
                i = _list_fn!(b, fr, _list_within, Int, i, 1, n)
            end
        end
        push!(subs, i)
    end
    arr = live ? cg.shadow === nothing ? cg.flat : _no_list(:discrete_cache) : cg.flat
    x, c, r = _list_place!(b, fr, subs, Iterators.repeated(1), cg.strides)
    r === nothing && !live && return _list_const(b, arr, 1 + x, c)
    r isa _KnownArg && !live && c == 0 && return _list_known!(fr, _ListElement(arr, 1 + x), Any[r])
    r isa _ListRef || return _list_read!(b, fr, :live, arr, 1 + x, c, something(r, 0))
    live && (c != 0) != (b.C > 1 && _range_is_lane_buffer(b.spec, arr)) && _no_list(:live_read_across_lanes)
    live || c == 0 || _no_list(:constant_differs_by_lane)
    return _list_push!(b, fr, :gather, (arr, 1 + x, c, live), Any[r], Float64)
end

# `arr[x + i]` as a function of `i`.
struct _ListElement
    arr::Vector{Float64}
    x::Int
end
(e::_ListElement)(i::Int) = e.arr[e.x + i]

# A state array (or a materialized one) at the subscripts `children`: outside
# its box it reads 0, and no later subscript is evaluated. `base` is the
# block's first slot when the call passes it.
function _list_state_gather!(b::_ListBuild, fr::_ListFrame, sg::_StateGather, base, children, ev::F) where {F}
    subs = Any[]
    inside = true
    for (d, ch) in enumerate(children)
        i = _list_sub!(b, fr, inside === true ? ev(ch) : _list_where(() -> ev(ch), fr, inside))
        lo, hi = sg.lo[d], sg.hi[d]
        if i isa _LaneAt
            (lo <= i.a && i.a + i.c * (b.C - 1) <= hi) || _no_list(:lane_subscript_out_of_range)
        else
            ok = _list_demand!(fr, _list_fn!(b, fr, _list_inside, Bool, i, lo, hi))
            ok === false && return 0.0
            if ok !== true
                i = _list_fn!(b, fr, _list_within, Int, i, lo, hi)
                inside = _list_bool!(b, fr, :and, inside, ok)
            end
        end
        push!(subs, i)
    end
    x, c, r = _list_place!(b, fr, subs, sg.lo, sg.strides)
    if base isa _KnownArg
        r = r === nothing ? base : r isa _KnownArg ? _list_known!(fr, _list_plus, Any[r, base]) :
            _no_list(:state_read_at_run_time)
    elseif base != 0
        x += base::Int
    end
    at = base == 0 ? sg : nothing
    v = r isa _ListRef ? _list_pick!(b, fr, sg, subs, x, c, r) :
        _list_read!(b, fr, :slots, at, x, c, something(r, 0))
    inside === true && return v
    return _list_push!(b, fr, :select, nothing, Any[inside, _list_operand!(b, fr, v), 0.0], Float64)
end

# The element at offset `x` of the gather `sg` (or at slot `x` itself).
_list_cell!(b::_ListBuild, ::Nothing, x::Int, c::Int) = _list_slot!(b, x, b.C > 1 ? c : 0)
_list_cell!(b::_ListBuild, sg::_StateGather, x::Int, c::Int) =
    _list_slot!(b, _sg_slot(sg, x), _list_lane_step(b, l -> _sg_slot(sg, x + c * l), c))

# One element of a gather whose subscripts are in part found at run time: the
# elements they can name are all at hand, and a selection per element picks one.
const _LIST_PICK_MAX = 64
function _list_pick!(b::_ListBuild, fr::_ListFrame, sg::_StateGather, subs, x::Int, c::Int, r::_ListRef)
    fr.up === nothing || _no_list(:state_read_at_run_time)
    dims = [d for d in eachindex(subs) if subs[d] isa _ListRef]
    prod(d -> sg.hi[d] - sg.lo[d] + 1, dims) <= _LIST_PICK_MAX || _no_list(:state_read_at_run_time)
    v = nothing
    for I in Iterators.product((0:(sg.hi[d] - sg.lo[d]) for d in dims)...)
        o = sum(i * sg.strides[d] for (i, d) in zip(I, dims))
        e = _list_cell!(b, sg, x + o, c)
        v = v === nothing ? e :
            _list_push!(b, fr, :select, nothing, Any[_list_fn!(b, fr, ==, Bool, r, o), e, v], Float64)
    end
    return v
end

# The element at `x + r` of a live array (`:live`) or of the slot space
# (`:slots`). A body does not read memory: its caller reads the element and
# passes it.
function _list_read!(b::_ListBuild, fr::_ListFrame, kind::Symbol, what, x::Int, c::Int, r)
    if r isa Int
        x += r
        fr.up === nothing && return kind === :live ? _list_live!(b, what, x, c) : _list_cell!(b, what, x, c)
    end
    at = r isa _KnownArg ? r.at : 0
    return _list_passed!(
        b, fr, (:read, kind, what, x, c, at),
        (kind, what === nothing ? UInt(0) : objectid(what), x, c, at), Float64
    )
end

# ---- Referenced bodies -------------------------------------------------------------------

# The array `a` is, through any forwarding, for the running bodies.
function _list_array(fr::Union{Nothing, _ListFrame}, a::_ArrArg)
    while a.data isa _FwdArr
        f = a.data::_FwdArr
        g = fr
        while g !== nothing && g.target !== f.target
            g = g.up
        end
        g === nothing && _no_list(:array_of_another_body)
        a = (g::_ListFrame).arrays[f.target.passed[f.j]]::_ArrArg
        fr = g
    end
    return a
end

function _list_arg_gather!(b::_ListBuild, fr::_ListFrame, nd::_Node, ev::F) where {F}
    ref = nd.payload::_ArgGatherRef
    tg = ref.target
    tg === fr.target || _no_list(:argument_of_another_body)
    bi = tg.baseidx[ref.j]
    if bi != 0
        base = fr.args[bi]
        base isa _KnownArg || base isa Float64 || _no_list(:block_base_at_run_time)
        at = _list_known!(fr, _list_base, Any[base])
        return _list_state_gather!(b, fr, tg.blocks[ref.j]::_StateGather, at, nd.children, ev)
    end
    a = fr.arrays[tg.passed[ref.j]]::_ArrArg
    a.kind === :state && return _list_state_gather!(b, fr, a.data::_StateGather, 0, nd.children, ev)
    return _list_gather!(b, fr, a.kind === :live, a.data::_ConstGatherArray, nd.children, ev)
end
_list_base(x::Float64) = unsafe_trunc(Int, x)

# A reference: its arguments in the caller, then the body they decide.
function _list_call!(b::_ListBuild, fr::_ListFrame, nd::_Node, ev::F) where {F}
    site = nd.payload::_CallSite
    tg = site.target
    args = Any[ev(c) for c in nd.children]
    arrays = Any[_list_array(fr, a) for a in site.arrays]
    shape = Any[x isa _ListRef ? :value : x isa _LaneAt ? x : :known for x in args]
    key = (tg, UInt[objectid(a.data) for a in arrays], shape)
    have = get!(() -> _LaneBody[], b.bodies, key)
    for body in have
        taped = _list_replay!(fr, body, args)
        taped === nothing || return _list_apply!(b, fr, body, args, taped, objectid(nd.children))
    end
    body = _list_body!(b, fr, tg, args, arrays)
    push!(have, body)
    taped = _list_replay!(fr, body, args)
    taped === nothing && error("internal error: lanes: a referenced body does not fit the call it was listed for")
    return _list_apply!(b, fr, body, args, taped, objectid(nd.children))
end

# The body's tape at the call's literals, in the caller's frame; `nothing` when
# they decide otherwise than the body was listed for.
function _list_replay!(fr::_ListFrame, body::_LaneBody, args::Vector{Any})
    taped = Any[]
    at(x::_KnownArg) = taped[x.at]
    at(x) = x
    for (f, xs) in body.tape
        v = f === :argument ? args[xs[1]] : try
                _list_known!(fr, f, Any[at(x) for x in xs])
        catch err
                # An operation the decisions below exclude for this call.
                err isa _NoLaneList && err.why === :constant_operation_raises ? nothing : rethrow()
        end
        push!(taped, v)
    end
    all(d -> _list_val(taped[d[1]]) === d[2], body.demands) || return nothing
    return taped
end

function _list_apply!(b::_ListBuild, fr::_ListFrame, body::_LaneBody, args, taped, site)
    foreach(d -> _list_demand!(fr, taped[d[1]]), body.demands)
    pass = Any[]
    for r in body.recipe
        x = r[1] === :value ? args[r[2]] : r[1] === :known ? taped[r[2]] :
            _list_read!(b, fr, r[2], r[3], r[4], r[5], r[6] == 0 ? 0 : taped[r[6]])
        x === nothing && _no_list(:constant_operation_raises)
        push!(pass, _list_operand!(b, fr, x))
    end
    v = _list_push!(b, fr, :call, (body, site), pass, Float64)
    body.fault === false || _list_fault!(b, fr, _list_push!(b, fr, :fault, nothing, Any[v], Bool))
    return v
end

function _list_body!(b::_ListBuild, up::_ListFrame, tg::_CallTarget, args::Vector{Any}, arrays::Vector{Any})
    fr = _ListFrame(tg, Any[], arrays, up)
    for (i, x) in enumerate(args)
        push!(
            fr.args, if x isa _ListRef
                _list_passed!(b, fr, (:value, i), (:value, i), _list_type(x, up))
            elseif x isa _LaneAt
                x
            else
                _list_taped!(fr, :argument, Any[i], _list_val(x))
            end
        )
    end
    v = _list_operand!(b, fr, _list_eval!(b, fr, tg.body, nothing, _NodeMap{Any}()))
    b.nbodies += 1
    return _LaneBody(b.nbodies, tg, fr.entries, Any[v], fr.fault, fr.tape, fr.demands, fr.recipe)
end

# ---- The build's stages -----------------------------------------------------------------

# A contraction nest as the build had it before emission (`_lane_nest_note!`).
struct _LaneNest
    refs::Vector{Base.RefValue{Int}}
    los::Vector{Int}
    steps::Vector{Int}
    lens::Vector{Int}
    outs::Vector{Int}
    body::_Node
    fold::Union{Nothing, _ACFold}
end

# Of cells listed by out slot, those of lane 1 (or of no lane): each with its
# ordinal and what both grow by per lane.
function _list_cells(b::_ListBuild, outs::AbstractVector{Int})
    b.C <= 1 && return [(c, 0, Int(s), 0) for (c, s) in enumerate(outs)]
    at = Dict{Int, Int}(s => c for (c, s) in enumerate(outs))
    cells = NTuple{4, Int}[]
    L = b.spec.percall[end]::StateLayout
    for (c, s) in enumerate(outs)
        lane = b.lanemap[s]
        lane > 1 && continue
        if lane == 0
            push!(cells, (c, 0, Int(s), 0))
            continue
        end
        bl = _lane_block_at(L, Int(s))::_ArrayBlock
        sh = _lane_array_shape(b.spec, bl.name)::Vector{String}
        st = bl.strides[findfirst(x -> x in b.spec.sets, sh)::Int]
        dc = get(at, s + st, 0) - c
        all(l -> get(at, s + l * st, 0) == c + l * dc, 1:(b.C - 1)) || _no_list(:cells_of_some_lanes)
        push!(cells, (c, dc, Int(s), st))
    end
    return cells
end

function _list_store!(b::_ListBuild, slot::Int, c::Int, v)
    v isa Union{Float64, _ListRef} || _no_list(:stored_value)
    slot <= b.nst ? (b.du[slot] = (v, c)) : (b.stored[slot] = (v, c))
    return nothing
end

function _list_kernel!(b::_ListBuild, K::_AccKernel)
    fr = b.top
    shared = IdDict{Any, Vector{Any}}()
    if _has_inv(K.cse)
        vs = shared[K.cse.inv_scratch] = Any[]
        cell = _ListCell(K, 1, 0, Any[1, 1, 1], shared, _NodeMap{Any}())
        foreach(r -> push!(vs, _list_eval!(b, fr, r, cell, cell.memo)), K.cse.inv_recipes)
    end
    function cell!(slot, c, at)
        cx = _ListCell(K, slot, c, at, shared, _NodeMap{Any}())
        if _has_cse(K.cse)
            vs = shared[K.cse.scratch] = Any[]
            foreach(r -> push!(vs, _list_eval!(b, fr, r, cx, cx.memo)), K.cse.recipes)
        end
        return _list_store!(b, slot, c, _list_eval!(b, fr, K.spine, cx, cx.memo))
    end
    cs = K.cells
    if _is_outs(cs)
        for (c, dc, s, st) in _list_cells(b, cs.outs)
            cell!(s, st, Any[dc == 0 ? c : _LaneAt(c, dc), 1, 1])
        end
    elseif !_is_cellless(cs) && !any(isempty, cs.ranges)
        axis = _range_lane_axis(b.spec, cs)
        if axis == 0 && b.C > 1
            _cellset_foreach_slot(s -> b.lanemap[s] > 0 && _no_list(:cells_of_some_lanes), cs)
        end
        rg = [d == axis ? (first(r):first(r)) : r for (d, r) in enumerate(cs.ranges)]
        for I in Iterators.product(rg...)
            slot = cs.base + sum(i * s for (i, s) in zip(I, cs.strides); init = 0)
            at = Any[d == axis ? _LaneAt(i, 1) : i for (d, i) in enumerate(I)]
            while length(at) < 3
                push!(at, 1)
            end
            cell!(slot, axis == 0 ? 0 : cs.strides[axis], at)
        end
    end
    return nothing
end

function _list_nest!(b::_ListBuild, g::_LaneNest)
    fr = b.top
    place(c, d) = g.los[d] + g.steps[d] * (div(c - 1, prod(@view g.lens[1:(d - 1)]; init = 1)) % g.lens[d])
    for (c, dc, slot, st) in _list_cells(b, g.outs)
        for (d, r) in enumerate(g.refs)
            i = place(c, d)
            di = dc == 0 ? 0 : place(c + dc, d) - i
            dc == 0 || all(l -> place(c + l * dc, d) == i + l * di, 1:(b.C - 1)) || _no_list(:uneven_lane_table)
            b.loops[r] = di == 0 ? i : _LaneAt(i, di)
        end
        term(memo = _NodeMap{Any}()) = _list_eval!(b, fr, g.body, nothing, memo)
        F = g.fold
        v = if F === nothing
            term()
        else
            f = _list_reducer(F.op)
            s = F.zerobar
            if _acfold_is_table(F)
                row(k) = isempty(F.row) ? k : F.row[k]
                es = F.seg[row(c)]:(F.seg[row(c) + 1] - 1)
                for l in 1:(dc == 0 ? 0 : b.C - 1)
                    fs = F.seg[row(c + l * dc)]:(F.seg[row(c + l * dc) + 1] - 1)
                    length(fs) == length(es) || _no_list(:terms_differ_by_lane)
                    all(col -> all(k -> col[fs[k]] == col[es[k]], eachindex(es)), F.cols) ||
                        _no_list(:terms_differ_by_lane)
                end
                if isempty(F.refs)
                    # A pointwise join has one term or none and gives the term
                    # itself, as its section does (`_cg_fold`): `0.0 + -0.0` is `0.0`.
                    isempty(es) || (s = term())
                else
                    for e in es
                        foreach((r, col) -> b.loops[r] = col[e], F.refs, F.cols)
                        s = _list_fn!(b, fr, f, Float64, s, term())
                    end
                end
            else
                for js in Iterators.product(F.ranges...)
                    foreach((r, j) -> b.loops[r] = j, F.refs, js)
                    s = _list_fn!(b, fr, f, Float64, s, term())
                end
            end
            foreach(r -> delete!(b.loops, r), F.refs)
            s
        end
        _list_store!(b, slot, st, v)
    end
    foreach(r -> delete!(b.loops, r), g.refs)
    return nothing
end

function _list_scan!(b::_ListBuild, S::_ScanFold)
    S.len >= 1 || return nothing
    f = S.oplus === :max ? _scan_max(S) : S.oplus === :min ? _scan_min(S) : _list_reducer(S.oplus)
    col(s) = s <= b.nst ? b.du : b.stored
    for l in 1:div(length(S.slots), S.len)
        slots = [S.slots[(l - 1) * S.len + k] for k in 1:S.len]
        b.C > 1 && b.lanemap[slots[1]] > 1 && continue
        acc = S.zerobar
        for s in slots
            term, c = get(() -> _no_list(:scan_term), col(s), s)
            next = _list_fn!(b, b.top, f, Float64, acc, term)
            _list_store!(b, s, c, S.inclusive ? next : acc)
            acc = next
        end
    end
    return nothing
end

function _list_stage!(b::_ListBuild, scalars, kernels, scans, contractions, recurrences)
    isempty(recurrences) || _no_list(:recurrence)
    for (slot, nd) in scalars
        b.C > 1 && b.lanemap[slot] > 0 && _no_list(:scalar_entry_of_a_lane)
        _list_store!(b, slot, 0, _list_eval!(b, b.top, nd, nothing, _NodeMap{Any}()))
    end
    foreach(K -> _list_kernel!(b, K), kernels)
    foreach(S -> _list_scan!(b, S), scans)
    for g in contractions
        g.nest === nothing && _no_list(:contraction_without_a_term)
        _list_nest!(b, g.nest::_LaneNest)
    end
    return nothing
end

# The observed slots a level fills.
function _list_owned!(owned::BitSet, lv)
    foreach(e -> push!(owned, e[1]), lv.scalars)
    foreach(K -> _cellset_foreach_slot(s -> push!(owned, s), K.cells), lv.kernels)
    foreach(S -> foreach(s -> push!(owned, s), S.slots), lv.scans)
    for g in lv.contractions
        g.nest === nothing && _no_list(:contraction_without_a_term)
        foreach(s -> push!(owned, s), (g.nest::_LaneNest).outs)
    end
    return nothing
end

# The list of the lane program being built: its fill levels that a call
# evaluates and its state equations. The levels kept between calls (const,
# forcing, time) stay sections of their own, and the list reads what they hold.
function _lane_list(spec::_LaneSpec, levels, state_eqs, n_states::Int)
    C = max(_range_lane_count(spec), 1)
    lanemap = C > 1 ? _lane_slot_map(spec) : Int32[]
    b = _ListBuild(
        spec, C, lanemap, n_states, _ListFrame(nothing, Any[], Any[], nothing),
        Dict{Int, Tuple{Any, Int}}(), Dict{Int, Tuple{Any, Int}}(), BitSet(),
        Dict{Any, Vector{_LaneBody}}(), 0, 0, IdDict{Any, Any}()
    )
    isempty(state_eqs.scalar_entries) || _no_list(:scalar_equations)
    called = [lv for lv in levels if lv.cadence in (:lane, :dynamic)]
    foreach(lv -> _list_owned!(b.owned, lv), called)
    for lv in called
        _list_stage!(b, lv.scalars, lv.kernels, lv.scans, lv.contractions, lv.recurrences)
    end
    _list_stage!(b, state_eqs.percell, state_eqs.kernels, state_eqs.scan_folds, state_eqs.contractions, ())
    isempty(b.du) && _no_list(:nothing_computed)
    return b
end
