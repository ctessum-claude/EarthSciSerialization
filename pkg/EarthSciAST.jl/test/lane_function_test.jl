# A lane program's one generated function (esm-libraries-spec §2.5.14, src/passes.jl):
# the backend passes `operation_pruning`, `equal_references`,
# `reference_common_part` and `lane_function`.
#
# Faults first (esm-spec §4.3.3). An out-of-range read of a const array raises
# if and only if some lane's evaluation takes it:
#   * in the operand an `ifelse` selects it raises, in the other it does not,
#     lane by lane, whatever the other lanes of the batch do;
#   * the same inside the body of a referenced template, in the second operand
#     of an `and`, and in the subscript of another read;
#   * an arrayed observed is evaluated over its whole range, so an element no
#     equation reads still raises, and a consumer's guard does not protect it.
# The report is the one the program makes with the passes off: same error, same
# message, and the workspace gives right values in the next call.
# Batches of 1, 3, 4 and 5 lanes: fewer than, exactly, and more than the lanes
# the function runs at a time.

using Test
using EarthSciAST
using ForwardDiff
include("testutils.jl")

const _LF_PASSES = ("operation_pruning", "equal_references", "reference_common_part", "lane_function")
const _LF_HAVE = filter(in([p.name for p in optimization_passes()]), _LF_PASSES)
_lf_off(names = _LF_HAVE) = Dict{String, Bool}(n => false for n in names)

# The bits of a result; a NaN's sign and payload are not part of a value, and the
# function may change them (`may_change` of its pass).
_lf_bits(v) = [isnan(x) ? UInt64(0x7ff8000000000000) : reinterpret(UInt64, x) for x in v]
_lf_faq(out, body; ranges = Dict("i" => Dict("from" => "x"))) = Dict{String, Any}(
    "op" => "faq", "output_idx" => Any[out...], "args" => Any[], "ranges" => ranges, "expr" => body
)
_lf_bins() = Dict("i" => Dict("from" => "x"), "b" => Dict("from" => "bin"))

const _LF_N = 6
_lf_tab() = jconst([0.25, 0.75, 1.5, 3.0])          # read at a subscript of 1..4
_lf_idx() = jconst([2.0, 9.0, 1.0, 4.0])            # its second entry names no entry of the table

# `D(z) = rhs(z)` at each cell of `x`, with an observed on `(x, bin)` when
# `observed` is given and the templates `templates`.
function _lf_doc(rhs; observed = nothing, templates = nothing)
    vars = Dict{String, Any}(
        "z" => Dict{String, Any}("type" => "unknown", "units" => "1", "shape" => Any["x"], "default" => 0.5)
    )
    eqs = Any[]
    if observed !== nothing
        vars["w"] = Dict{String, Any}("type" => "unknown", "units" => "1", "shape" => Any["x", "bin"])
        push!(eqs, Dict("lhs" => "w", "rhs" => _lf_faq(("i", "b"), observed; ranges = _lf_bins())))
    end
    push!(eqs, Dict("lhs" => _lf_faq(("i",), jD(jidx("z", "i"))), "rhs" => _lf_faq(("i",), rhs)))
    model = Dict{String, Any}("variables" => vars, "equations" => eqs)
    templates === nothing || (model["expression_templates"] = templates)
    return Dict{String, Any}(
        "esm" => "2.0.0", "metadata" => Dict("name" => "lane_faults", "authors" => ["test"]),
        "index_sets" => Dict(
            "x" => Dict("kind" => "interval", "size" => _LF_N),
            "bin" => Dict("kind" => "interval", "size" => 3)
        ),
        "models" => Dict("M" => model)
    )
end

_lf_ref(name, v) = Dict{String, Any}(
    "op" => "apply_expression_template", "args" => Any[], "name" => name,
    "bindings" => Dict{String, Any}("v" => v)
)

const _LF_Z = jidx("z", "i")
_lf_taken(v) = jop("ifelse", jop(">", v, 0.0), jidx(_lf_tab(), v), jop("-", v))
const _LF_TEMPLATES = Dict{String, Any}(
    "pick" => Dict{String, Any}("params" => Any["v"], "body" => _lf_taken("v"))
)
_lf_in(z, lo = 1, hi = 4) = lo <= z <= hi

# name => (document, whether a cell with state `z` takes an out-of-range read)
const _LF_CASES = (
    "a selected operand" => (_lf_doc(_lf_taken(_LF_Z)), z -> z > 0 && !_lf_in(z)),
    "a template body" => (
        _lf_doc(
            jop("+", _lf_ref("pick", _LF_Z), _lf_ref("pick", jop("-", _LF_Z, 2.0)));
            templates = _LF_TEMPLATES
        ),
        z -> (z > 0 && !_lf_in(z)) || (z > 2 && !_lf_in(z - 2)),
    ),
    "a reference in an operand" => (
        _lf_doc(
            jop("ifelse", jop("<", _LF_Z, 6.0), _lf_ref("pick", _LF_Z), 7.0);
            templates = _LF_TEMPLATES
        ),
        z -> 0 < z < 6 && !_lf_in(z),
    ),
    "the second operand of an and" => (
        _lf_doc(
            jop(
                "ifelse", jop("and", jop(">", _LF_Z, 0.0), jop(">", jidx(_lf_tab(), _LF_Z), 0.5)),
                jop("*", 2.0, _LF_Z), _LF_Z
            )
        ),
        z -> z > 0 && !_lf_in(z),
    ),
    "a subscript read from a table" => (
        _lf_doc(jop("ifelse", jop(">", _LF_Z, 0.0), jidx(_lf_tab(), jidx(_lf_idx(), _LF_Z)), 0.0)),
        z -> z > 0 && (!_lf_in(z) || z == 2),
    ),
    "an element of an observed no equation reads" => (
        _lf_doc(
            jop("ifelse", jop(">", _LF_Z, 0.0), jidx("w", "i", 1), jop("-", _LF_Z));
            observed = jidx(_lf_tab(), jop("+", _LF_Z, "b"))
        ),
        z -> !_lf_in(z + 1) || !_lf_in(z + 3),
    ),
    "a guard in the observed's own definition" => (
        _lf_doc(
            jop("+", jidx("w", "i", 1), jidx("w", "i", 3));
            observed = jop("ifelse", jop("<=", jop("+", _LF_Z, "b"), 4.0), jidx(_lf_tab(), jop("max", jop("+", _LF_Z, "b"), 0.0)), 0.0)
        ),
        z -> z + 1 < 1,
    ),
)

# States per cell: in range everywhere; an out-of-range value a lane does not
# take; one it does, in the first, a middle and the last lane of a batch.
const _LF_STATES = (
    [1.0, 1.0, 1.0, 1.0, 1.0, 1.0],
    [1.0, -3.0, 1.0, -9.0, 1.0, 1.0],
    [3.0, 1.0, 1.0, 1.0, 1.0, 1.0],
    [1.0, 1.0, 9.0, 1.0, 1.0, 1.0],
    [1.0, 1.0, 1.0, 9.0, 1.0, 1.0],
    [1.0, 1.0, 1.0, 1.0, 5.0, 1.0],
    [-3.0, 2.0, -1.0, 4.0, 0.0, 3.0],
    [NaN, 1.0, 1.0, 1.0, NaN, 1.0],
)

# The bits of a batch, or the message it raises.
function _lf_outcome(lp, ws, p, z, cells)
    n = size(cells, 2)
    u = Float64[z[c] for c in vec(cells)]
    du = fill(NaN, n)
    try
        rhs!(du, lp, ws, u, Float64[], p, 0.0, default_forcing_set(lp), cells, n)
    catch e
        return sprint(showerror, e)
    end
    return _lf_bits(du)
end

@testset "a lane's out-of-range read (§4.3.3): $name" for (name, (doc, faults)) in _LF_CASES
    on = esm_problem(doc, (0.0, 1.0))
    off = esm_problem(doc, (0.0, 1.0); passes = _lf_off())
    lon, loff = (lanes(rhs_program(p), :cells, ["x"]; chunk = 8) for p in (on, off))
    won, woff = rhs_workspace(lon), rhs_workspace(loff)
    # These programs do run as one function, and not with the passes off.
    @test won.f!.whole !== nothing && woff.f!.whole === nothing
    calm = ones(_LF_N)
    for z in _LF_STATES, L in (1, 3, 4, 5)
        cells = Int32[c for _ in 1:1, c in 1:L]
        got = _lf_outcome(lon, won, on.p, z, cells)
        @test got == _lf_outcome(loff, woff, off.p, z, cells)
        bad = any(c -> faults(z[c]), 1:L)
        @test (got isa String) == bad
        bad && @test occursin("E_TREEWALK_CONSTARRAY_OOB", got)
        # The workspace serves the next call.
        bad && @test _lf_outcome(lon, won, on.p, calm, cells) == _lf_outcome(loff, woff, off.p, calm, cells)
    end
end

# ---- The passes ------------------------------------------------------------------
#
# A model with something for each pass: an observed per cell of `(x, bin)` whose
# elements repeat work, one fixed by the cell alone, one of the time, one (`y`) whose
# elements are equal, and a template called at two places with two elements of it,
# which pruning finds equal, and with one argument all its calls share.

const _LFP_TEMPLATES = Dict{String, Any}(
    "rate" => Dict{String, Any}(
        "params" => Any["a", "c"],
        "body" => jop("+", jop("*", jop("exp", jop("-", "c")), jop("sqrt", jop("+", jop("*", "a", "a"), 1.0))), jop("^", jop("+", "c", 2.0), 0.3))
    )
)
_lf_call(name; kw...) = Dict{String, Any}(
    "op" => "apply_expression_template", "args" => Any[], "name" => name,
    "bindings" => Dict{String, Any}(String(k) => v for (k, v) in kw)
)
_lf_rate(a) = _lf_call("rate"; a = a, c = jop("*", _LF_Z, _LF_Z))

function _lf_pass_doc(; bins = 3, last = jop("sin", _LF_Z))
    rhs = jop(
        "+", _lf_rate(_LF_Z), jop("*", 2.0, _lf_rate(jidx("y", "i", 1))), _lf_rate(jidx("y", "i", 2)),
        jidx("w", "i", 1), jop("*", jidx("w", "i", 2), jidx("g", "i")), jidx("h", "i"), last
    )
    doc = _lf_doc(rhs; observed = jop("/", jop("*", _LF_Z, jop("exp", jop("*", -0.1, "b"))), jop("+", 1.0, jop("*", _LF_Z, _LF_Z), jop("^", "b", 1.5))), templates = _LFP_TEMPLATES)
    doc["index_sets"]["bin"]["size"] = bins
    model = doc["models"]["M"]
    model["variables"]["y"] = Dict{String, Any}("type" => "unknown", "units" => "1", "shape" => Any["x", "bin"])
    pushfirst!(model["equations"], Dict("lhs" => "y", "rhs" => _lf_faq(("i", "b"), jop("+", jop("*", 1.5, _LF_Z), 1.0); ranges = _lf_bins())))
    for (v, body) in (("g", jop("*", 0.5, "i")), ("h", jop("*", jop("cos", "t"), "i")))
        model["variables"][v] = Dict{String, Any}("type" => "unknown", "units" => "1", "shape" => Any["x"])
        pushfirst!(model["equations"], Dict("lhs" => v, "rhs" => _lf_faq(("i",), body)))
    end
    return doc
end

const _LFP_Z = ([0.3, -1.2, 2.5, 0.0, 7.0, -0.0], [NaN, Inf, 1.0e-310, -Inf, 1.0, 3.0])

function _lf_du(lp, ws, p, z, t, L)
    cells = Int32[mod1(c, _LF_N) for _ in 1:1, c in 1:L]
    du = fill(NaN, L)
    rhs!(du, lp, ws, Float64[z[c] for c in vec(cells)], Float64[], p, t, default_forcing_set(lp), cells, L)
    return _lf_bits(du)
end
_lf_lanes(prob) = lanes(rhs_program(prob), :cells, ["x"]; chunk = 8)

@testset "the passes of a lane program's one function (§2.5.14)" begin
    @testset "the register" begin
        ps = [p for p in optimization_passes() if p.name in _LF_PASSES]
        @test [p.name for p in ps] == collect(_LF_PASSES)
        @test all(p -> p.level === :backend && p.backends == (:native,) && p.default_on, ps)
        @test [p.may_change for p in ps] == [:nan_payload, :nothing, :nothing, :nan_payload]
    end

    doc = _lf_pass_doc()
    off = esm_problem(doc, (0.0, 1.0); passes = _lf_off())
    loff = _lf_lanes(off)
    woff = rhs_workspace(loff)
    @test woff.f!.whole === nothing

    sets = [[n for (k, n) in enumerate(_LF_PASSES) if (m >> (k - 1)) & 1 == 1] for m in 0:7]
    for names in sets
        # Each pass over the list off alone and with the others: the same bits.
        prob = esm_problem(doc, (0.0, 1.0); passes = _lf_off(names))
        lp = _lf_lanes(prob)
        ws = rhs_workspace(lp)
        @test ws.f!.whole !== nothing
        f = Dict(r.name => r.fired for r in EarthSciAST.pass_records(lp))
        for n in _LF_PASSES
            # Equal arguments are found by the pruning.
            @test (f[n] > 0) == (!(n in names) && (n != "equal_references" || !("operation_pruning" in names)))
        end
        for z in _LFP_Z, t in (0.0, 0.7), L in (1, 3, 4, 5, 8)
            @test _lf_du(lp, ws, prob.p, z, t, L) == _lf_du(loff, woff, off.p, z, t, L)
        end
    end

    @testset "an argument the body does not read" begin
        # `z` is read only where `c` is not positive, which the literal decides.
        twice(name) = jop("*", _lf_call(name; a = "a"), _lf_call(name; a = jop("*", 2.0, "a")))
        templates = Dict{String, Any}(
            "inner" => Dict{String, Any}("params" => Any["a"], "body" => jop("+", jop("sin", "a"), "a")),
            "outer" => Dict{String, Any}(
                "params" => Any["a", "c", "z"], "body" => jop("ifelse", jop(">", "c", 0.0), twice("inner"), "z")
            )
        )
        outer(a, z) = _lf_call("outer"; a = a, c = 1.0, z = z)
        unread = _lf_doc(jop("*", outer(_LF_Z, jop("exp", _LF_Z)), outer(jop("*", 2.0, _LF_Z), _LF_Z)); templates = templates)
        runs = map([_lf_off(names) for names in sets]) do passes
            prob = esm_problem(unread, (0.0, 1.0); passes = passes)
            lp = _lf_lanes(prob)
            ws = rhs_workspace(lp)
            @test ws.f!.whole !== nothing
            [_lf_du(lp, ws, prob.p, z, 0.0, L) for z in _LFP_Z for L in (1, 4, 5)]
        end
        @test allequal(runs)
    end

    on = esm_problem(doc, (0.0, 1.0))
    lon = _lf_lanes(on)
    won = rhs_workspace(lon)

    @testset "a call allocates nothing" begin
        q, fs = Float64[], default_forcing_set(lon)
        function bytes(du, lp, ws, u, q, p, fs, L)
            cells = Int32[mod1(c, _LF_N) for _ in 1:1, c in 1:L]
            rhs!(du, lp, ws, u, q, p, 0.0, fs, cells, L)
            rhs!(du, lp, ws, u, q, p, 0.0, fs, cells, L)
            return @allocated rhs!(du, lp, ws, u, q, p, 0.0, fs, cells, L)
        end
        for L in (1, 4, 7)
            u, du = ones(L), zeros(L)
            bytes(du, lon, won, u, q, on.p, fs, L)
            @test bytes(du, lon, won, u, q, on.p, fs, L) == 0
        end
    end

    @testset "dual numbers run the sections" begin
        D(x, d) = ForwardDiff.Dual{:lf}(x, d)
        n = length(won.u)
        duals = map((lon => won, loff => woff)) do (lp, ws)
            _lf_du(lp, ws, on.p, _LFP_Z[1], 0.0, 8)        # sets the lanes the next call reads
            du = fill(D(NaN, NaN), n)
            ws.f!(du, [D(x, 1.0) for x in ws.u], on.p, 0.0)
            (_lf_bits(ForwardDiff.value.(du)), _lf_bits(ForwardDiff.partials.(du, 1)))
        end
        @test duals[1] == duals[2]
        # And the next Float64 call is the function's again.
        @test _lf_du(lon, won, on.p, _LFP_Z[1], 0.7, 5) == _lf_du(loff, woff, off.p, _LFP_Z[1], 0.7, 5)
    end

    @testset "programs that keep their sections" begin
        # A list over the limit, and an operation that may raise by itself.
        total = Dict{String, Any}(
            "op" => "faq", "output_idx" => Any[], "args" => Any[], "reduce" => "+",
            "ranges" => Dict("b" => Dict("from" => "bin")), "expr" => jidx("w", "i", "b")
        )
        for d in (_lf_pass_doc(; bins = 5000, last = total), _lf_pass_doc(; last = jop("asin", jop("/", _LF_Z, 100.0))))
            a, b = esm_problem(d, (0.0, 1.0)), esm_problem(d, (0.0, 1.0); passes = _lf_off())
            la, lb = _lf_lanes(a), _lf_lanes(b)
            wa, wb = rhs_workspace(la), rhs_workspace(lb)
            @test wa.f!.whole === nothing
            @test only(r for r in EarthSciAST.pass_records(la) if r.name == "lane_function").fired == 0
            @test _lf_du(la, wa, a.p, _LFP_Z[1], 0.0, 5) == _lf_du(lb, wb, b.p, _LFP_Z[1], 0.0, 5)
        end
    end
end

@testset "a pointwise join gives its one term, signed zero and all" begin
    # `w[i, b, c]` holds `-z[i]` where the keys of `b` and `c` are equal, and 0
    # elsewhere: a join that reduces nothing adds nothing to its term.
    doc = _lf_doc(jop("+", _LF_Z, 0.0))
    model = doc["models"]["M"]
    for (k, v) in (("kb", [1, 2, 3]), ("kc", [3, 2, 9]))
        model["variables"][k] = Dict{String, Any}("type" => "parameter", "units" => "1", "shape" => Any["bin"], "default" => v)
    end
    model["variables"]["w"] = Dict{String, Any}("type" => "unknown", "units" => "1", "shape" => Any["x", "bin", "bin"])
    joined = _lf_faq(("i", "b", "c"), jop("-", _LF_Z); ranges = merge(_lf_bins(), Dict("c" => Dict("from" => "bin"))))
    joined["join"] = Any[Dict("on" => Any[Any["kb", "kc"]])]
    z = [0.0, 2.0, 0.0, 0.0, -1.5, 0.0]
    for (b, c, value) in ((2, 2, x -> -x), (3, 1, x -> -x), (1, 1, x -> 0.0))
        model["equations"] = Any[
            Dict("lhs" => "w", "rhs" => joined),
            Dict("lhs" => _lf_faq(("i",), jD(jidx("z", "i"))), "rhs" => _lf_faq(("i",), jidx("w", "i", b, c))),
        ]
        got = map((Dict{String, Bool}(), _lf_off())) do passes
            prob = esm_problem(doc, (0.0, 1.0); passes)
            lp = _lf_lanes(prob)
            ws = rhs_workspace(lp)
            @test (ws.f!.whole !== nothing) == isempty(passes)
            _lf_du(lp, ws, prob.p, z, 0.0, 6)
        end
        @test got[1] == got[2] == _lf_bits(value.(z))
    end
end

# The observeds fixed by the cells alone are kept between calls of the sections and
# not by the function: a call the function runs must not leave the sections, which
# run the call a lane faults in, with the values of other cells.
@testset "a fault after calls at other cells and times" begin
    d = _lf_pass_doc(; last = _lf_taken(_LF_Z))
    on, off = esm_problem(d, (0.0, 1.0)), esm_problem(d, (0.0, 1.0); passes = _lf_off())
    lon, loff = _lf_lanes(on), _lf_lanes(off)
    won, woff = rhs_workspace(lon), rhs_workspace(loff)
    @test won.f!.whole !== nothing
    good, bad = [1.0, 2.0, 3.0, 4.0, 1.5, 2.5], [1.0, 2.0, 9.0, 4.0, 1.5, 2.5]
    for (z, cs) in ((good, 1:4), (bad, 3:5), (good, 2:6), (bad, 1:6), (good, 4:5), (good, 1:6))
        cells = Int32[c for _ in 1:1, c in cs]
        @test _lf_outcome(lon, won, on.p, z, cells) == _lf_outcome(loff, woff, off.p, z, cells)
    end
end

@testset "equal calls of cell_program share one program" begin
    op = rhs_program(esm_problem(_lf_pass_doc(), (0.0, 1.0)))
    cp = EarthSciAST.cell_program(op, ["x"]; chunk = 4)
    @test EarthSciAST.cell_program(op, ["x"]; chunk = 4) === cp
    @test EarthSciAST.cell_program(op, ["x"]; chunk = 8) !== cp
    @test EarthSciAST.cell_program(rhs_program(esm_problem(_lf_pass_doc(), (0.0, 1.0))), ["x"]; chunk = 4) !== cp
end

# A caller that holds programs of several types calls them through a field of no
# concrete type, where Julia may allocate a copy of the program for each call: it
# must be a few references, whatever the program holds.
@testset "a program is passed by reference" begin
    cp = EarthSciAST.cell_program(rhs_program(esm_problem(_lf_pass_doc(), (0.0, 1.0))), ["x"]; chunk = 4)
    @test sizeof(typeof(cp)) == sizeof(Int) * fieldcount(typeof(cp))
end
