# Indexed array producers lifted to their own observeds (tree_walk/hoist.jl,
# "INDEXED ARRAY PRODUCERS"): an array `faq` read by `index` in the body of an
# equation's array `faq`, reading only the enclosing cell's coarser indices, is
# filled once per call instead of being rebuilt at every read of every output
# cell. The lift changes which kernels exist, never a value: `:native` agrees
# bitwise with `:interpreter`, which lifts nothing.

using Test
using EarthSciAST

const HIP = EarthSciAST

_hip_op(o, a...) = Dict{String, Any}("op" => o, "args" => Any[a...])
_hip_ix(a...) = _hip_op("index", a...)

# A column producer `Q[m] = 2·u[c, m]` over `[1, n]`, and a max-plus suffix
# producer reading it, `P[j] = max_{i ≥ j} (Q[i] - 0.1·u[c, j])`, the shape
# ESD's scan sedimentation writes for a column's departure points.
function _hip_producers(n::Int)
    Q = Dict{String, Any}(
        "op" => "faq", "args" => Any[], "output_idx" => Any["m"],
        "ranges" => Dict("m" => Any[1, n]),
        "expr" => _hip_op("*", 2.0, _hip_ix("u", "c", "m"))
    )
    P = Dict{String, Any}(
        "op" => "faq", "args" => Any[], "output_idx" => Any["j"],
        "ranges" => Dict("i" => Any[1, n], "j" => Any[1, n]),
        "filter" => _hip_op(">=", "i", "j"), "semiring" => "max_sum",
        "expr" => _hip_op("-", _hip_ix(Q, "i"), _hip_op("*", 0.1, _hip_ix("u", "c", "j")))
    )
    return Q, P
end

# `D(v[c, k])` reads `P` at three subscripts, two behind an `ifelse`, and `Q`
# once at a subscript that reads `P`.
function _hip_doc(nx::Int, n::Int)
    Q, P = _hip_producers(n)
    km1 = _hip_op("max", _hip_op("-", "k", 1), 1)
    body = _hip_op(
        "+",
        _hip_op(
            "ifelse", _hip_op(">", _hip_ix("u", "c", "k"), 0.5),
            _hip_op("+", _hip_ix(P, "k"), _hip_ix(P, 1)),
            _hip_ix(P, km1)
        ),
        _hip_ix(Q, _hip_op("min", _hip_op("max", _hip_op("floor", _hip_ix(P, n)), 1), n))
    )
    rhs = Dict{String, Any}(
        "op" => "faq", "args" => Any[], "output_idx" => Any["c", "k"],
        "ranges" => Dict("c" => Dict("from" => "x"), "k" => Dict("from" => "lev")),
        "expr" => body
    )
    return Dict{String, Any}(
        "esm" => "2.0.0",
        "metadata" => Dict("name" => "hip"),
        "index_sets" => Dict(
            "x" => Dict("kind" => "interval", "size" => nx),
            "lev" => Dict("kind" => "interval", "size" => n)
        ),
        "models" => Dict(
            "M" => Dict(
                "variables" => Dict(
                    "u" => Dict("type" => "unknown", "shape" => ["x", "lev"], "default" => 1.0),
                    "v" => Dict("type" => "unknown", "shape" => ["x", "lev"], "default" => 0.0)
                ),
                "equations" => Any[
                    Dict("lhs" => Dict("op" => "D", "args" => Any["u"], "wrt" => "t"), "rhs" => 0.0),
                    Dict(
                        "lhs" => Dict("op" => "D", "args" => Any["v"], "wrt" => "t"),
                        "rhs" => rhs
                    ),
                ]
            )
        )
    )
end

@testset "indexed array producers are lifted (hoist.jl)" begin
    nx, n = 4, 6
    doc = _hip_doc(nx, n)
    ics = Dict{String, Any}()
    for c in 1:nx, k in 1:n
        ics["M.u[$c,$k]"] = 0.5 + 0.4 * sin(1.3 * c + 0.7 * k)
        ics["M.v[$c,$k]"] = 0.0
    end
    dus = map((:native, :interpreter)) do comp
        f!, u0, p, _t, vm = HIP.Internal.build(doc; initial_conditions = ics, compiler = comp)
        du = fill(NaN, length(u0))
        f!(du, u0, p, 0.0)
        [du[vm["M.v[$c,$k]"]] for c in 1:nx for k in 1:n]
    end
    @test reinterpret(UInt64, dus[1]) == reinterpret(UInt64, dus[2])
    @test !any(isnan, dus[1]) && any(!iszero, dus[1])

    # The hand value at one cell.
    u(c, k) = 0.5 + 0.4 * sin(1.3 * c + 0.7 * k)
    Pv(c, j) = maximum(2.0 * u(c, i) - 0.1 * u(c, j) for i in j:n)
    want = [
        (u(c, k) > 0.5 ? Pv(c, k) + Pv(c, 1) : Pv(c, max(k - 1, 1))) +
            2.0 * u(c, min(max(floor(Pv(c, n)), 1), n))
            for c in 1:nx for k in 1:n
    ]
    @test dus[1] ≈ want rtol = 1.0e-14

    rep = HIP.Internal.build(doc; initial_conditions = ics, compiler = :native).report
    @test count(r -> occursin("hoisted aggregate", r.rule), rep.compiler_report.rules) >= 2

    # The lift on the typed model.
    v(x) = HIP.VarExpr(x)
    ix(a...) = HIP.OpExpr("index", HIP.ASTExpr[a...])
    isets = Dict(
        "x" => HIP.IndexSet("interval"; size = nx),
        "lev" => HIP.IndexSet("interval"; size = n)
    )
    vars = Dict{String, HIP.ModelVariable}(
        x => HIP.ModelVariable(HIP.UnknownVariable; shape = ["x", "lev"]) for x in ("u", "v")
    )
    cellfaq(body) = HIP.OpExpr(
        "faq", HIP.ASTExpr[]; output_idx = Any["c", "k"],
        ranges = Dict{String, Any}("c" => HIP.IndexSetRef("x"), "k" => HIP.IndexSetRef("lev")),
        expr_body = body
    )
    colfaq(body; rng = Any[1, n]) = HIP.OpExpr(
        "faq", HIP.ASTExpr[]; output_idx = Any["m"],
        ranges = Dict{String, Any}("m" => rng), expr_body = body
    )
    Dt = HIP.OpExpr("D", HIP.ASTExpr[v("v")]; wrt = "t")
    lift(body) = HIP._hoist_nested_reductions(
        HIP.Model(vars, [HIP.Equation(Dt, cellfaq(body))]), isets
    )

    @testset "a column producer read twice is one observed" begin
        Q = colfaq(ix(v("u"), v("c"), v("m")))
        mm, is2, _ = lift(HIP.OpExpr("+", HIP.ASTExpr[ix(Q, v("k")), ix(Q, HIP.IntExpr(1))]))
        @test length(mm.equations) == 2
        h = mm.equations[2].lhs::HIP.VarExpr
        @test HIP._is_hoisted_name(h.name)
        @test mm.variables[h.name].shape == ["x", string(HIP._HOIST_INTERVAL_SET, n)]
        @test is2[string(HIP._HOIST_INTERVAL_SET, n)].size == n
        @test (mm.equations[2].rhs::HIP.OpExpr).output_idx == Any["c", "m"]
        r = (mm.equations[1].rhs::HIP.OpExpr).expr_body::HIP.OpExpr
        same(a, b) = HIP.serialize_expression(a) == HIP.serialize_expression(b)
        @test same(r.args[1], ix(h, v("c"), v("k")))
        @test same(r.args[2], ix(h, v("c"), HIP.IntExpr(1)))
    end

    @testset "what does not qualify" begin
        # Reads the whole cell (`k` too): one value per output cell already.
        Qk = colfaq(HIP.OpExpr("*", HIP.ASTExpr[ix(v("u"), v("c"), v("m")), v("k")]))
        mm, _, _ = lift(ix(Qk, v("k")))
        @test length(mm.equations) == 1
        # Reads a binder of an enclosing reduction.
        Qj = colfaq(HIP.OpExpr("*", HIP.ASTExpr[ix(v("u"), v("c"), v("m")), v("jj")]))
        red = HIP.OpExpr(
            "faq", HIP.ASTExpr[]; output_idx = Any[],
            ranges = Dict{String, Any}("jj" => Any[1, n]), expr_body = ix(Qj, v("jj"))
        )
        mm, _, _ = lift(red)
        @test count(eq -> eq.lhs isa HIP.VarExpr && HIP._is_hoisted_name(eq.lhs.name), mm.equations) <= 1
        @test !any(
            eq -> eq.lhs isa HIP.VarExpr && HIP._is_hoisted_name(eq.lhs.name) &&
                (eq.rhs::HIP.OpExpr).output_idx == Any["c", "m"], mm.equations
        )
        # An output range that does not start at 1.
        Q2 = colfaq(ix(v("u"), v("c"), v("m")); rng = Any[2, n])
        mm, _, _ = lift(ix(Q2, v("k")))
        @test length(mm.equations) == 1
    end
end
