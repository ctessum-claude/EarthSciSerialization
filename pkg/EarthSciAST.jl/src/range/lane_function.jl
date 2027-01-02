# range/lane_function.jl — a lane program's list of operations (lane_list.jl) made
# shorter and run as one generated function.
#
# Four passes of the register (passes.jl), each on by default:
#   * `operation_pruning` works on the list alone: an operation whose operands
#     are all known is done at build, an operation repeated on the same operands
#     is done once, and one no output and no fault flag depends on is left out.
#     Every emitter of the list gets the shorter one.
#   * `equal_references` makes two references written at different places of the
#     document one call when they are to the same body with equal arguments.
#   * `reference_common_part` takes out of a body called several times what
#     depends on no argument that differs between its calls, into a function of
#     its own that is called once.
#   * `lane_function` is the emitter for a processor: one function for the whole
#     program, cells outermost and four at a time, in place of a section per
#     equation. The choice of loop order is its own; the list has none. A
#     selection stays a selection and every shape is fixed.
#
# A referenced body is a function of its own and is called once per distinct
# set of arguments. Nothing here copies a body into a caller. Its arguments are
# what differs between its calls: one that every call passes as the same
# literal is that literal in the body.
#
# A program whose list holds more than `_LANE_FUNCTION_MAX` operations after
# pruning keeps its sections: the function's compile time grows with the list.

const _LANE_FUNCTION_MAX = 15_000
# Lanes the function runs at a time; the rest run one at a time.
const _LANE_WIDTH = 4

# ---- The list, pruned -----------------------------------------------------------

# The lane itself or one body: its entries, its results and its fault flag.
mutable struct _Listed
    entries::Vector{_ListEntry}
    outs::Vector{Any}
    fault::Any
end

_entry_is_op(e::_ListEntry) = !(e.kind in (:state, :kept, :live, :param, :time, :arg, :call, :fault, :out))
_list_ops(L::_Listed) = count(_entry_is_op, L.entries)

_entry_key(f::Tuple) = map(_entry_key, f)
_entry_key(f::Union{Int, Bool, Symbol, Nothing}) = f
_entry_key(f) = objectid(f)

# The value of entry `e` with operands `as`, when it is one of them or known.
# Returns `nothing` when it is neither.
function _entry_fold(e::_ListEntry, as::Vector{Any}, faults)
    k = e.kind
    known(x) = !(x isa _ListRef)
    if k === :select
        known(as[1]) && return as[1] ? as[2] : as[3]
        _list_key(as[2]) == _list_key(as[3]) && return as[2]
    elseif k === :and || k === :or
        for (x, y) in ((as[1], as[2]), (as[2], as[1]))
            known(x) && return k === :and ? (x ? y : false) : (x ? true : y)
        end
        _list_key(as[1]) == _list_key(as[2]) && return as[1]
    elseif k === :not
        known(as[1]) && return !as[1]
    elseif k === :truth
        known(as[1]) && return _list_one(as[1])
    elseif k === :fn
        if all(known, as)
            v = _dynamic(e.f, as...)
            return v
        end
    elseif k === :gather
        arr, x, c, live = e.f
        known(as[1]) && !live && return arr[x + as[1]]
    elseif k === :fault
        return faults(as[1]) ? nothing : false
    end
    return nothing
end

# `L` without repeated, known and unread operations. Calls of one body at equal
# arguments are one call when they are the same reference (`sites`) or always.
# Returns the number of entries left out.
function _list_prune!(L::_Listed, listed::Dict{Int, _Listed}; sites::Bool)
    now = Vector{Any}(undef, length(L.entries))
    out = _ListEntry[]
    seen = Dict{Any, Int}()
    at(x) = x isa _ListRef ? now[x.id] : x
    faults(x) = (B = get(listed, out[x.id].f[1].id, nothing); B === nothing || B.fault !== false)
    for (i, e) in enumerate(L.entries)
        as = Any[at(x) for x in e.a]
        v = _entry_fold(e, as, faults)
        if v !== nothing
            now[i] = v
            continue
        end
        fk = e.kind === :call ? (e.f[1].id, sites ? e.f[2] : UInt(0)) : _entry_key(e.f)
        j = get!(seen, (e.kind, fk, _list_keys(as))) do
            push!(out, _ListEntry(e.kind, e.f, as, e.T))
            length(out)
        end
        now[i] = _ListRef(j)
    end
    n = length(L.entries)
    L.entries, L.outs, L.fault = out, Any[at(x) for x in L.outs], at(L.fault)
    _list_sweep!(L)
    return n - length(L.entries)
end

# `L` without the entries neither a result nor the fault flag depends on.
function _list_sweep!(L::_Listed)
    live = falses(length(L.entries))
    mark(x) = x isa _ListRef && (live[x.id] = true)
    foreach(mark, L.outs)
    mark(L.fault)
    for i in length(L.entries):-1:1
        live[i] && foreach(mark, L.entries[i].a)
    end
    place = cumsum(live)
    at(x) = x isa _ListRef ? _ListRef(place[x.id]) : x
    L.entries = _ListEntry[_ListEntry(e.kind, e.f, Any[at(x) for x in e.a], e.T) for (e, l) in zip(L.entries, live) if l]
    L.outs = Any[at(x) for x in L.outs]
    L.fault = at(L.fault)
    return L
end

_list_calls(L::_Listed) = [i for (i, e) in enumerate(L.entries) if e.kind === :call]

function _with_args!(L::_Listed, i::Int, as::Vector{Any})
    e = L.entries[i]
    L.entries[i] = _ListEntry(e.kind, e.f, as, e.T)
    return nothing
end

# The bodies `L` calls, directly or through others, callers first.
function _list_bodies(L::_Listed, listed::Dict{Int, _Listed})
    order = _LaneBody[]
    seen = Set{Int}()
    function visit(M)
        for i in _list_calls(M)
            body = M.entries[i].f[1]::_LaneBody
            body.id in seen && continue
            push!(seen, body.id)
            visit(listed[body.id])
            push!(order, body)
        end
        return
    end
    visit(L)
    return reverse!(order)
end

# Body `B` as its calls `calls` (`(caller, entry)`) use it: an argument every
# call passes as the same literal is that literal, two that are equal in every
# call are one, and one no result depends on is not passed. Returns whether a
# call passes fewer arguments than before.
function _list_bind!(B::_Listed, calls, listed)
    passed = [L.entries[i].a for (L, i) in calls]
    now = Dict{Int, Any}()
    first_at = Dict{Any, Int}()
    for (j, e) in enumerate(B.entries)
        e.kind === :arg || continue
        k = e.f::Int
        keys = Any[(calls[c][1] === calls[1][1] ? 0 : objectid(calls[c][1]), _list_key(passed[c][k])) for c in eachindex(calls)]
        if all(as -> !(as[k] isa _ListRef), passed) && allequal(x[2] for x in keys)
            now[j] = passed[1][k]
        else
            m = get!(first_at, keys, j)
            m == j || (now[j] = _ListRef(m))
        end
    end
    at(x) = x isa _ListRef ? get(now, x.id, x) : x
    B.entries = _ListEntry[_ListEntry(e.kind, e.f, Any[at(x) for x in e.a], e.T) for e in B.entries]
    B.outs = Any[at(x) for x in B.outs]
    B.fault = at(B.fault)
    _list_prune!(B, listed; sites = true)
    kept = Int[]
    for (j, e) in enumerate(B.entries)
        e.kind === :arg || continue
        push!(kept, e.f::Int)
        B.entries[j] = _ListEntry(:arg, length(kept), e.a, e.T)
    end
    for (c, (L, i)) in enumerate(calls)
        _with_args!(L, i, passed[c][kept])
    end
    return length(kept) < length(passed[1])
end

# The part of body `B` that depends on no argument that differs between its
# calls, as a body of its own called once, ahead of them. Only for a body all
# whose calls one caller makes. Returns the new body's list, or `nothing`.
function _list_common_part!(B::_Listed, calls, id::Int, name)
    L = calls[1][1]
    (length(calls) > 1 && all(c -> c[1] === L, calls)) || return nothing
    passed = [L.entries[i].a for (_, i) in calls]
    same = falses(length(B.entries))
    for (j, e) in enumerate(B.entries)
        same[j] = e.kind === :arg ? allequal(_list_key(as[e.f::Int]) for as in passed) :
            any(x -> x isa _ListRef, e.a) && all(x -> !(x isa _ListRef) || same[x.id], e.a)
    end
    used = Int[]
    function use(x)
        x isa _ListRef && same[x.id] && B.entries[x.id].kind !== :arg && !(x.id in used) && push!(used, x.id)
        return
    end
    for (j, e) in enumerate(B.entries)
        same[j] || foreach(use, e.a)
    end
    foreach(use, B.outs)
    use(B.fault)
    # A call in the common part gives its value and its flag to the callers of
    # the part as values of their own.
    isempty(used) && return nothing
    sort!(used)
    # The new body: the common entries, its arguments the common ones they read.
    M = _Listed(copy(B.entries), Any[_ListRef(j) for j in used], false)
    _list_sweep!(M)
    take = Int[]
    for (j, e) in enumerate(M.entries)
        e.kind === :arg || continue
        push!(take, e.f::Int)
        M.entries[j] = _ListEntry(:arg, length(take), e.a, e.T)
    end
    body = _LaneBody(
        id, name, _ListEntry[], M.outs, false, Tuple{Any, Vector{Any}}[], Tuple{Int, Any}[], Any[]
    )
    # The body reads its results as arguments.
    n = length(passed[1])
    for (m, j) in enumerate(used)
        B.entries[j] = _ListEntry(:arg, n + m, Any[], B.entries[j].T)
    end
    _list_sweep!(B)
    # The caller calls the new body first.
    at1 = minimum(i for (_, i) in calls)
    args = Any[passed[1][k] for k in take]
    ready = maximum((x.id for x in args if x isa _ListRef); init = 0)
    ready < at1 || error("internal error: lanes: a common argument is computed after the first call")
    extra = length(used) + 1
    at(x) = x isa _ListRef && x.id >= at1 ? _ListRef(x.id + extra) : x
    new = L.entries[1:(at1 - 1)]
    push!(new, _ListEntry(:call, (body, UInt(0)), args, Nothing))
    for (m, j) in enumerate(M.outs)
        push!(new, _ListEntry(:out, m, Any[_ListRef(at1)], M.entries[j.id].T))
    end
    mine = Set{Int}(i for (_, i) in calls)
    for i in at1:length(L.entries)
        e = L.entries[i]
        as = Any[at(x) for x in e.a]
        i in mine && append!(as, (_ListRef(at1 + m) for m in eachindex(used)))
        push!(new, _ListEntry(e.kind, e.f, as, e.T))
    end
    L.entries = new
    L.outs = Any[at(x) for x in L.outs]
    L.fault = at(L.fault)
    return body => M
end

# The passes over the list of `b`, as the plan has them: the lane, and the list
# of each body it still calls by the body's number.
function _lane_passes(b::_ListBuild, plan)
    slots = sort!(collect(keys(b.du)))
    top = _Listed(b.top.entries, Any[b.du[s][1] for s in slots], b.top.fault)
    listed = Dict{Int, _Listed}()
    for bodies in values(b.bodies), body in bodies
        listed[body.id] = _Listed(body.entries, body.outs, body.fault)
    end
    left, merged, parts = 0, 0, 0
    if plan.prune_operations
        left += _list_prune!(top, listed; sites = true)
    end
    join!(L) = plan.merge_references && (merged += _list_merge!(L; sites = false))
    join!(top)
    done = Set{Int}()
    while true
        body = nothing
        for x in _list_bodies(top, listed)
            x.id in done || (body = x; break)
        end
        body === nothing && break
        push!(done, body.id)
        B = listed[body.id]
        callers = _Listed[top]
        append!(callers, (listed[x.id] for x in _list_bodies(top, listed)))
        calls() = [(L, i) for L in callers for i in _list_calls(L) if L.entries[i].f[1].id == body.id]
        if plan.prune_operations
            n = length(B.entries)
            fewer = _list_bind!(B, calls(), listed)
            left += n - length(B.entries)
            # What only a dropped argument read is not computed, and two calls
            # may have become equal.
            fewer && foreach(L -> left += _list_merge!(L; sites = true), callers)
        end
        foreach(join!, callers)
        if plan.split_references
            b.nbodies += 1
            part = _list_common_part!(B, calls(), b.nbodies, body.target)
            if part !== nothing
                listed[part[1].id] = part[2]
                push!(done, part[1].id)
                parts += 1
                foreach(_list_sweep!, callers)
            end
        end
    end
    if plan.prune_operations
        # What calls made one have made equal; callees first, because a call's
        # flag is known once its body's is.
        for L in Iterators.reverse([top; [listed[x.id] for x in _list_bodies(top, listed)]])
            left += _list_prune!(L, listed; sites = true)
        end
        _pass_fired!("operation_pruning", left)
    end
    plan.merge_references && _pass_fired!("equal_references", merged)
    plan.split_references && _pass_fired!("reference_common_part", parts)
    return slots, top, listed
end

# The calls of `L` to one body at equal arguments as one call: those of one
# reference (`sites`), or those written at different places of the document too.
# Entries nothing reads are left out. Returns the number of calls that leaves out.
function _list_merge!(L::_Listed; sites::Bool)
    n = length(_list_calls(L))
    n == 0 && return 0
    seen = Dict{Any, Int}()
    now = Dict{Int, _ListRef}()
    at(x) = x isa _ListRef ? get(now, x.id, x) : x
    for (i, e) in enumerate(L.entries)
        # Until two calls are one, every entry stands.
        if !isempty(now) && any(x -> x isa _ListRef && haskey(now, x.id), e.a)
            _with_args!(L, i, Any[at(x) for x in e.a])
        end
        e.kind in (:call, :fault, :out) || continue
        fk = e.kind === :call ? (e.f[1].id, sites ? e.f[2] : UInt(0)) : e.f
        j = get!(seen, (e.kind, fk, _list_keys(L.entries[i].a)), i)
        j == i || (now[i] = _ListRef(j))
    end
    L.outs = Any[at(x) for x in L.outs]
    L.fault = at(L.fault)
    _list_sweep!(L)
    return n - length(_list_calls(L))
end

# ---- One lane or four --------------------------------------------------------------
#
# The function's source is the same for one lane and for four: a value is a
# number, or four of them in a vector register's shape, and an operation is
# `_lane_op(f, x...)`. On four lanes the four basic operations and the
# comparisons are the processor's; any other `f` is called lane by lane.

const _Wide{T} = NTuple{_LANE_WIDTH, VecElement{T}}
const _WideF = _Wide{Float64}
const _WideB = _Wide{Bool}

@inline _wide(x::T) where {T <: Union{Float64, Bool, Int}} = ntuple(_ -> VecElement(x), Val(_LANE_WIDTH))
@inline _wide(x::_Wide) = x

@generated function _lane_op(f::F, xs::Vararg{Any, N}) where {F, N}
    wide = [T <: _Wide for T in xs]
    any(wide) || return Expr(:block, Expr(:meta, :inline), :(f($((:(xs[$i]) for i in 1:N)...))))
    one(k) = :(VecElement(f($((wide[i] ? :(xs[$i][$k].value) : :(xs[$i]) for i in 1:N)...))))
    return Expr(:block, Expr(:meta, :inline), Expr(:tuple, (one(k) for k in 1:_LANE_WIDTH)...))
end

const _WIDE_LLVM = "<$(_LANE_WIDTH) x double>"
const _WIDE_NEG = "%r = fneg $_WIDE_LLVM %0\nret $_WIDE_LLVM %r"
for (f, op) in ((:+, "fadd"), (:-, "fsub"), (:*, "fmul"), (:/, "fdiv"))
    ir = "%r = $op $_WIDE_LLVM %0, %1\nret $_WIDE_LLVM %r"
    @eval @inline _lane_op(::typeof($f), x::_WideF, y::_WideF) =
        Base.llvmcall($ir, _WideF, Tuple{_WideF, _WideF}, x, y)
end
for (f, op) in ((:<, "olt"), (:<=, "ole"), (:>, "ogt"), (:>=, "oge"), (:(==), "oeq"), (:!=, "une"))
    W = _LANE_WIDTH
    ir = "%c = fcmp $op $_WIDE_LLVM %0, %1\n%r = zext <$W x i1> %c to <$W x i8>\nret <$W x i8> %r"
    @eval @inline _lane_op(::typeof($f), x::_WideF, y::_WideF) =
        Base.llvmcall($ir, _WideB, Tuple{_WideF, _WideF}, x, y)
end
for f in (:+, :-, :*, :/, :<, :<=, :>, :>=, :(==), :!=)
    @eval @inline _lane_op(::typeof($f), x::_WideF, y::Float64) = _lane_op($f, x, _wide(y))
    @eval @inline _lane_op(::typeof($f), x::Float64, y::_WideF) = _lane_op($f, _wide(x), y)
end
@inline _lane_op(::typeof(-), x::_WideF) =
    Base.llvmcall(_WIDE_NEG, _WideF, Tuple{_WideF}, x)
@inline _lane_op(::typeof(_list_nonzero), x::_WideF) = _lane_op(!=, x, 0.0)

@inline _lane_select(c::Bool, x::Float64, y::Float64) = ifelse(c, x, y)
@inline _lane_select(c::Bool, x, y) = ifelse(c, _wide(x), _wide(y))
@inline _lane_select(c::_WideB, x, y) = _wide_select(c, _wide(x), _wide(y))
@inline _lane_truth(c) = _lane_select(c, 1.0, 0.0)
@inline _lane_and(x::Bool, y::Bool) = x & y
@inline _lane_or(x::Bool, y::Bool) = x | y
@inline _lane_and(x, y) = _wide_and(_wide(x), _wide(y))
@inline _lane_or(x, y) = _wide_or(_wide(x), _wide(y))
@inline _lane_not(x::Bool) = !x
@inline _lane_any(x::Bool) = x
let W = _LANE_WIDTH, B = "<$W x i8>"
    sel = "%c = trunc $B %0 to <$W x i1>\n%r = select <$W x i1> %c, $_WIDE_LLVM %1, $_WIDE_LLVM %2\nret $_WIDE_LLVM %r"
    @eval @inline _wide_select(c::_WideB, x::_WideF, y::_WideF) =
        Base.llvmcall($sel, _WideF, Tuple{_WideB, _WideF, _WideF}, c, x, y)
    for (f, op) in ((:_wide_and, "and"), (:_wide_or, "or"), (:_wide_xor, "xor"))
        @eval @inline $f(x::_WideB, y::_WideB) =
            Base.llvmcall($("%r = $op $B %0, %1\nret $B %r"), _WideB, Tuple{_WideB, _WideB}, x, y)
    end
end
@inline _lane_not(x::_WideB) = _wide_xor(x, _wide(true))
@inline _lane_any(x::_WideB) = _any_true(x)
@inline _any_true(x::_WideB) = reduce(|, ntuple(k -> x[k].value, Val(_LANE_WIDTH)))

# The elements `a[i], a[i + c], …` of the lanes at hand, and the same stored.
# `c` is 1 in every layout whose first axis is the lanes'.
@inline _lane_load(::Val{1}, a, i::Int, ::Val) = @inbounds a[i]
@inline _lane_load(::Val{_LANE_WIDTH}, a::Vector{Float64}, i::Int, ::Val{1}) =
    GC.@preserve a unsafe_load(Ptr{_WideF}(pointer(a, i)))
@inline _lane_load(::Val{_LANE_WIDTH}, a, i::Int, ::Val{c}) where {c} =
    @inbounds ntuple(k -> VecElement(a[i + (k - 1) * c]), Val(_LANE_WIDTH))
@inline _lane_store(::Val{1}, a, i::Int, ::Val, x::Float64) = (@inbounds a[i] = x; nothing)
@inline _lane_store(::Val{_LANE_WIDTH}, a::Vector{Float64}, i::Int, ::Val{1}, x) =
    (GC.@preserve a unsafe_store!(Ptr{_WideF}(pointer(a, i)), _wide(x)); nothing)
@inline function _lane_store(::Val{_LANE_WIDTH}, a, i::Int, ::Val{c}, x) where {c}
    y = _wide(x)
    @inbounds Base.Cartesian.@nexprs 4 k -> a[i + (k - 1) * c] = y[k].value
    return nothing
end
# The element at a place found at run time, `s` the lanes' own steps.
@inline _lane_gather(::Val{1}, a, i::Int, ::Val) = @inbounds a[i]
@inline _lane_gather(::Val{_LANE_WIDTH}, a, i::Int, ::Val{0}) = @inbounds a[i]
@inline _lane_gather(::Val{_LANE_WIDTH}, a, i, ::Val{c}) where {c} = (
    j = _wide(i); @inbounds ntuple(k -> VecElement(a[j[k].value + (k - 1) * c]), Val(_LANE_WIDTH))
)

# ---- The function ---------------------------------------------------------------------

# Collects the arrays the code reads, each once.
struct _LaneArrays
    arrays::Vector{Vector{Float64}}
    at::IdDict{Any, Int}
end
_lane_array!(A::_LaneArrays, a::Vector{Float64}) = get!(A.at, a) do
    push!(A.arrays, a)
    length(A.arrays)
end

_lane_local(i::Int) = Symbol(:v, i)

# What entry `i` computes, as an expression of the locals. `name` gives an
# operand, `W` the lanes at a time and `l` the first one's number from 0.
function _lane_expr(L::_Listed, i::Int, name::N, A::_LaneArrays, fns) where {N}
    e = L.entries[i]
    k = e.kind
    as = Any[name(x) for x in e.a]
    if k === :fn
        f = nameof(e.f)
        getglobal(@__MODULE__, f) === e.f || error("internal error: lanes: $f is no name of this module")
        return Expr(:call, :_lane_op, f, as...)
    elseif k === :select
        return :(_lane_select($(as...)))
    elseif k === :and || k === :or || k === :not || k === :truth
        return Expr(:call, Symbol(:_lane_, k), as...)
    elseif k === :state || k === :kept
        x, c = e.f
        return :(_lane_load(W, $(k === :state ? :u : :o), $x + $c * l, Val($c)))
    elseif k === :live
        a, x, c = e.f
        return :(_lane_load(W, arrays[$(_lane_array!(A, a))], $x + $c * l, Val($c)))
    elseif k === :gather
        a, x, c, _ = e.f
        return :(_lane_gather(W, arrays[$(_lane_array!(A, a))], _lane_op(+, $(as[1]), $x + $c * l), Val($c)))
    elseif k === :param
        return :(_read_param(p, $(QuoteNode(e.f[1])), $(e.f[2])))
    elseif k === :time
        return :(Float64(t))
    elseif k === :call
        return Expr(:call, fns[e.f[1].id], :W, :l, :arrays, as...)
    end
    error("internal error: lanes: no code for an entry of kind $k")
end

# The statements of entries `is` of `L`.
function _lane_statements(L::_Listed, is, name, A::_LaneArrays, fns, listed)
    st = Any[]
    for i in is
        e = L.entries[i]
        v = _lane_local(i)
        if e.kind === :call
            B = listed[e.f[1].id]
            one = length(B.outs) == 1 && B.fault === false
            r = one ? v : Symbol(:r, i)
            push!(st, :($r = $(_lane_expr(L, i, name, A, fns))))
            one || e.T === Nothing || push!(st, :($v = $r[1]))
        elseif e.kind === :fault || e.kind === :out
            r = Symbol(:r, (e.a[1]::_ListRef).id)
            B = listed[L.entries[e.a[1].id].f[1].id]
            one = length(B.outs) == 1 && B.fault === false
            push!(st, :($v = $(one ? _lane_local(e.a[1].id) : :($r[$(e.kind === :fault ? length(B.outs) + 1 : e.f)]))))
        else
            push!(st, :($v = $(_lane_expr(L, i, name, A, fns))))
        end
    end
    return st
end

# A body as a function of its `n` arguments, those it does not read among them.
function _lane_body_def(B::_Listed, n::Int, A::_LaneArrays, fns, listed)
    params = Dict{Int, Symbol}()
    for (i, e) in enumerate(B.entries)
        e.kind === :arg && (params[e.f::Int] = _lane_local(i))
    end
    name(x) = x isa _ListRef ? _lane_local(x.id) : x
    st = _lane_statements(B, (i for (i, e) in enumerate(B.entries) if e.kind !== :arg), name, A, fns, listed)
    res = Any[name(x) for x in B.outs]
    B.fault === false || push!(res, name(B.fault))
    push!(st, :(return $(length(res) == 1 ? res[1] : Expr(:tuple, res...))))
    return Expr(
        :function, Expr(:tuple, :W, :l, :arrays, (get(params, k, Symbol(:unread, k)) for k in 1:n)...),
        Expr(:block, st...)
    )
end

# The pieces of a lane program's function: the generated function and the
# arrays it reads, its room for the values every lane shares, and the number of
# lanes a call runs (`_lane_geometry!`).
struct _LaneFunction{F}
    f::F
    arrays::Vector{Vector{Float64}}
    shared::Vector{Float64}
    marks::Vector{Int}
    lanes::Vector{Int}
    # Compiled once, not once per generated function.
    Base.@nospecializeinfer _LaneFunction(@nospecialize(f), arrays, shared, marks, lanes) =
        new{typeof(f)}(f, arrays, shared, marks, lanes)
end

function _lane_emit(b::_ListBuild, slots::Vector{Int}, top::_Listed, listed::Dict{Int, _Listed})
    A = _LaneArrays(Vector{Float64}[], IdDict{Any, Int}())
    bodies = reverse!(_list_bodies(top, listed))    # callees first
    fns = Dict{Int, Any}()
    height = Dict{Int, Int}()
    passed = Dict{Int, Int}()
    for L in (top, values(listed)...), i in _list_calls(L)
        passed[L.entries[i].f[1].id] = length(L.entries[i].a)
    end
    for body in bodies
        B = listed[body.id]
        h = 1 + maximum((height[B.entries[i].f[1].id] for i in _list_calls(B)); init = 0)
        height[body.id] = h
        fns[body.id] = only(_cg_subfn_list(Expr[_lane_body_def(B, passed[body.id], A, fns, listed)], Int[h]))
    end
    # What no lane changes is computed once per call, ahead of the lanes.
    es = top.entries
    varies = falses(length(es))
    for (i, e) in enumerate(es)
        varies[i] = (e.kind in (:state, :kept) && e.f[2] != 0) || (e.kind in (:live, :gather) && e.f[3] != 0) ||
            any(x -> x isa _ListRef && varies[x.id], e.a)
    end
    own(x) = x isa _ListRef ? _lane_local(x.id) : x
    once = _lane_statements(top, (i for i in eachindex(es) if !varies[i]), own, A, fns, listed)
    place = Dict{Int, Any}()
    nf, ni = 0, 0
    function shared(x)
        (x isa _ListRef && !varies[x.id]) || return own(x)
        return get!(place, x.id) do
            v = _lane_local(x.id)
            if es[x.id].T === Float64
                push!(once, :(shared[$(nf += 1)] = $v))
                :(shared[$nf])
            elseif es[x.id].T === Int
                push!(once, :(marks[$(ni += 1)] = $v))
                :(marks[$ni])
            else
                push!(once, :(marks[$(ni += 1)] = $v))
                :(marks[$ni] != 0)
            end
        end
    end
    lane = _lane_statements(top, (i for i in eachindex(es) if varies[i]), shared, A, fns, listed)
    for (s, x) in zip(slots, top.outs)
        c = b.du[s][2]
        push!(lane, :(_lane_store(W, du, $s + $c * l, Val($c), $(shared(x)))))
    end
    push!(lane, :(return $(top.fault isa _ListRef ? :(_lane_any($(shared(top.fault)))) : top.fault)))
    inb(st) = Expr(:macrocall, Symbol("@inbounds"), LineNumberNode(0, Symbol("ess-lane-function")), Expr(:block, st...))
    each = only(
        _cg_subfn_list(
            Expr[Expr(:function, Expr(:tuple, :W, :l, :du, :u, :o, :arrays, :shared, :marks), inb(lane))],
            Int[1 + maximum(values(height); init = 0)]
        )
    )
    step = _LANE_WIDTH
    ex = Expr(
        :function, :((du, u, o, p, t, arrays, shared, marks, n)), quote
            W = Val(1)
            l = 0
            $(inb(once))
            bad = false
            while l + $step <= n
                bad |= $each(Val($step), l, du, u, o, arrays, shared, marks)
                l += $step
            end
            while l < n
                bad |= $each(Val(1), l, du, u, o, arrays, shared, marks)
                l += 1
            end
            return bad
        end
    )
    f = RuntimeGeneratedFunctions.RuntimeGeneratedFunction(@__MODULE__, @__MODULE__, ex)
    lanes = Int[b.C]
    b.C > 1 && _range_lane_geometry!(b.spec, lanes, [(1, _CG_LANE_LEN, 0)])
    return _LaneFunction(f, A.arrays, _ws_scratch!(zeros(nf)), _ws_scratch!(zeros(Int, ni)), lanes)
end

# Runs the function: whether a lane took an out-of-range read.
@inline _run_lane_function(g::_LaneFunction, du, u, o, p, t) =
    g.f(du, u, o, p, t, g.arrays, g.shared, g.marks, @inbounds g.lanes[1])

_range_nest(::_LaneSpec, refs, los, steps, lens, outs, body, fold) =
    _LaneNest(refs, los, steps, lens, outs, body, fold)

function _range_lane_function(spec::_LaneSpec, levels, state_eqs, n_states::Int)
    plan = _compiler_plan_now()
    (spec.fragment || !plan.lane_function) && return nothing
    try
        b = _lane_list(spec, levels, state_eqs, n_states)
        slots, top, listed = _lane_passes(b, plan)
        n = _list_ops(top) + sum(B -> _list_ops(listed[B.id]), _list_bodies(top, listed); init = 0)
        _count!(:lane_list_operations, n)
        n <= _LANE_FUNCTION_MAX || _no_list(:list_over_the_limit, string(n))
        g = _lane_emit(b, slots, top, listed)
        _pass_fired!("lane_function")
        return g
    catch err
        err isa _NoLaneList || rethrow()
        _count!(Symbol(:lane_list_, err.why))
        _pass_fired!("lane_function", 0)
        return nothing
    end
end
