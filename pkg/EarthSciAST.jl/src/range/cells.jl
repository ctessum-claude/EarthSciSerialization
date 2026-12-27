# Evaluation at cells (API_SPEC §5.8, "Evaluation at cells"): a program
# evaluated at a run-time list of cells, in the program's own layout.
#
# A cell is one combination of indices on a list of index sets, the cell sets.
# A call takes the program's whole-domain inputs and a list of cells and writes,
# for each listed cell, every element of every written state that lies on that
# cell, each equal bit for bit to the whole-domain evaluation (`rhs!` of the
# program); every other element of `du` is left as it was. It computes only
# what the listed cells depend on.
#
# The program is the lane program over the cell sets with every other axis
# whole in each lane (`lanes(op, :columns, sets)`): a lane is one cell. A state
# over exactly the cell sets is one element per lane, a state over more a
# column per lane; a state that does not carry every cell set is left out when
# the program neither reads it nor writes it anything but zero, and a call
# does not write it. A call copies the cells from the whole-domain inputs to the
# lane program's own memory, evaluates them, and copies the lanes back.

# Where values sit in the internal layout of the lane program and in the
# whole-domain one, for all blocks with the same strides: `at[e]` is lane 1's
# internal slot of element `e`, `lstride` the step from lane to lane, and
# `slots[e]` the whole-domain slot of the element at index zero of every cell
# set, so that at a cell it is that plus the cell's indices times `strides`.
struct _CellCopy
    strides::Vector{Int}
    lstride::Int
    at::Vector{Int}
    slots::Vector{Int}
end

# Add to `copies` the block `whole` that `lane` copies.
function _cell_copy!(copies::Vector{_CellCopy}, whole::TileBlock, lane::_LaneCopy, sets::Vector{String}, what)
    strides = zeros(Int, length(sets))
    base = whole.base
    inner = Tuple{Int, UnitRange{Int}}[]
    for (d, s) in enumerate(whole.sets)
        k = findfirst(==(s), sets)
        if k === nothing
            push!(inner, (whole.strides[d], whole.storage[d]))
        else
            strides[k] = whole.strides[d]
            base -= first(whole.storage[d]) * whole.strides[d]
        end
    end
    all(s -> s in whole.sets, sets) || throw(
        _box_invalid(
            join(sets, ", "),
            "cell_program: the $what block '$(whole.name)' does not carry every cell set"
        )
    )
    # The column, first inner axis fastest (the lane layout's order).
    column = Int[base]
    for (stride, r) in inner
        column = Int[c + j * stride for j in 0:(length(r) - 1) for c in column]
    end
    k = findfirst(c -> c.strides == strides && c.lstride == lane.lstride, copies)
    k === nothing && (push!(copies, _CellCopy(strides, lane.lstride, Int[], Int[])); k = length(copies))
    append!(copies[k].at, lane.slot1)
    append!(copies[k].slots, column)
    return copies
end

# A whole-domain buffer as the lane program's call sees it: lane `l` is the
# cell `cells[:, l]` of it. `offsets` is the call's scratch.
struct _AtCells{B, C}
    buf::B
    copies::Vector{_CellCopy}
    cells::C
    offsets::Vector{Int}
end

# How far lanes `s0+1 … s0+w` are from index zero, those past `m` as the first.
@inline function _cell_offsets!(x::_AtCells, c::_CellCopy, s0::Int, m::Int, w::Int)
    @inbounds for l in 1:w
        o = 0
        for k in eachindex(c.strides)
            o += Int(x.cells[k, s0 + (l <= m ? l : 1)]) * c.strides[k]
        end
        x.offsets[l] = o
    end
    return x.offsets
end

function _lane_copy_in!(U, x::_AtCells, ::Vector{_LaneCopy}, ::Int, s0::Int, m::Int, w::Int)
    buf = x.buf
    for c in x.copies
        off, at, slots = _cell_offsets!(x, c, s0, m, w), c.at, c.slots
        @inbounds for e in eachindex(at, slots)
            for l in 1:w
                U[at[e] + (l - 1) * c.lstride] = buf[slots[e] + off[l]]
            end
        end
    end
    return nothing
end

function _lane_copy_out!(x::_AtCells, D, ::Vector{_LaneCopy}, ::Int, s0::Int, m::Int)
    buf = x.buf
    for c in x.copies
        off, at, slots = _cell_offsets!(x, c, s0, m, m), c.at, c.slots
        @inbounds for e in eachindex(at, slots)
            for l in 1:m
                buf[slots[e] + off[l]] = D[at[e] + (l - 1) * c.lstride]
            end
        end
    end
    return nothing
end

"""
    CellProgram

A program evaluated at a run-time list of cells ([`cell_program`](@ref)).
Evaluate it with [`rhs!`](@ref) on whole-domain buffers in the program's
[`tile_layout`](@ref), with a workspace from [`rhs_workspace`](@ref).
Reentrant across distinct workspaces.
"""
struct CellProgram{P}
    lanes::P
    sets::Vector{String}
    exts::Vector{Int}
    u::Vector{_CellCopy}
    aux::Vector{_CellCopy}
    du::Vector{_CellCopy}
    n_u::Int
    n_aux::Int
end

"""
    CellWorkspace

Buffers for one [`CellProgram`](@ref) call: the lane program's workspace and
the place of each lane's cell in the whole-domain buffers.
"""
struct CellWorkspace{W}
    ws::W
    offsets::Vector{Int}
end

"""
    cell_program(op::RhsProgram, sets; chunk = 64) -> CellProgram

The program `op` at a run-time list of cells of the index sets `sets` (API_SPEC
§5.8, "Evaluation at cells"), evaluated `chunk` cells at a time. A rule that
reads another cell of a state along a cell set raises `compiler_refused_rule`;
a set that is not an index set of the program, or a state that lacks a cell
set and that the program reads or writes rows other than zero,
`range_box_invalid`.
"""
Base.@nospecializeinfer function cell_program(@nospecialize(op::RhsProgram), sets; chunk::Int = _LANE_CHUNK)
    S = String[String(s) for s in sets]
    isempty(S) && throw(_box_invalid("", "cell_program: at least one cell set is needed"))
    chunk > 0 || throw(_box_invalid(join(S, ", "), "cell_program: chunk must be positive"))
    lp = lanes(op, :columns, S; chunk = chunk)
    whole = tile_layout(op)
    lay = lane_layout(lp)
    find(n) = begin
        k = findfirst(b -> b.name == n, vcat(whole.u, whole.aux))
        k === nothing && throw(
            _box_invalid(join(S, ", "), "cell_program: the lane block '$n' has no whole-domain block")
        )
        vcat(whole.u, whole.aux)[k]
    end
    u, aux, du = _CellCopy[], _CellCopy[], _CellCopy[]
    writes = Set{String}(op.writes)
    for (b, plan) in zip(lay.u, lp.ucopy)
        # A call gathers no state the program does not read (`state_reads`).
        b.name in op.reads && _cell_copy!(u, find(b.name), plan, S, "state")
        b.name in writes && _cell_copy!(du, find(b.name), plan, S, "state")
    end
    foreach((b, plan) -> _cell_copy!(aux, find(b.name), plan, S, "auxiliary"), lay.aux, lp.acopy)
    return CellProgram(lp, S, copy(lp.exts), u, aux, du, whole.n_u, whole.n_aux)
end

pass_records(cp::CellProgram) = pass_records(cp.lanes)

rhs_workspace(cp::CellProgram) =
    CellWorkspace(rhs_workspace(cp.lanes), zeros(Int, cp.lanes.C))

"""
    rhs!(du, cp::CellProgram, cw::CellWorkspace, u, aux, p, t, fs, cells) -> du

Evaluate `cp` at `cells` (an integer `[D, n]` matrix, column `c` cell `c`'s
1-based index on each cell set, rows in [`cell_program`](@ref)'s set order),
`u`, `aux` and `du` in the program's whole-domain [`tile_layout`](@ref). For
each listed cell, every element of every written state on that cell is set to
the whole-domain evaluation's value, bit for bit; every other element of `du`
is left as it was. A cell listed twice is evaluated twice, to the same value.
"""
function rhs!(
        du::AbstractVector, cp::CellProgram, cw::CellWorkspace, u::AbstractVector,
        aux::AbstractVector, p, t::Real, fs::ForcingSet, cells::AbstractMatrix
    )
    length(u) == cp.n_u || throw(
        DimensionMismatch("rhs!: `u` has $(length(u)) elements; the layout has $(cp.n_u)")
    )
    length(aux) == cp.n_aux || throw(
        DimensionMismatch("rhs!: `aux` has $(length(aux)) elements; the layout has $(cp.n_aux)")
    )
    length(du) == cp.n_u || throw(
        DimensionMismatch("rhs!: `du` has $(length(du)) elements; the layout has $(cp.n_u)")
    )
    size(cells, 1) == length(cp.sets) || throw(
        DimensionMismatch(
            "rhs!: `cells` has $(size(cells, 1)) rows; the cell sets are $(join(cp.sets, ", "))"
        )
    )
    n = size(cells, 2)
    n == 0 && return du
    _lane_check_cells(cp.lanes, cells, n, "rhs!")
    # An output view can overlap a later batch's inputs, including when a
    # cell is repeated and the caller uses its state buffer as output.
    u = Base.mightalias(du, u) ? copy(u) : u
    aux = Base.mightalias(du, aux) ? copy(aux) : aux
    p = p isa AbstractArray && Base.mightalias(du, p) ? copy(p) : p
    cells = Base.mightalias(du, cells) ? copy(cells) : cells
    _check_workspace(cp.lanes.shared, cw.ws)
    _check_parameters(cp.lanes.shared, p, "rhs!")
    out = _AtCells(du, cp.du, cells, cw.offsets)
    state = _AtCells(u, cp.u, cells, cw.offsets)
    other = _AtCells(aux, cp.aux, cells, cw.offsets)
    _lane_rhs!(out, cp.lanes, cw.ws, state, other, p, _ -> Float64(t), fs, cells, n, n)
    return du
end
