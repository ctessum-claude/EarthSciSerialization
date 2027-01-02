# range/lane_recurrence.jl — a causal recurrence (esm-spec §4.3.1.1) in a lane
# program's list of operations (lane_list.jl).
#
# The sweep's frame is fixed when the program is built, so its steps are too:
# each cell of the frame is listed like a cell of any other equation, under the
# same counters, with every position before it listed first. What the cell reads
# of the recurrence itself is then a value the list already holds, the one
# stored at that position. No kind of entry is added.

# The sweep `S`: its cells in the frame's own order, the first axis fastest. Off
# the recurrence axis a self-read has lag 0 (`_recurrence_reads_verdict`), so
# this order lists every position a cell reads before the cell, as the sweep does.
function _list_recurrence!(b::_ListBuild, S::_RecurrenceSweep)
    F = S.fold
    # A join that gives a cell one term or none returns the term itself, which
    # a fold from 0̄ does not (the sign of a zero).
    F !== nothing && _acfold_is_table(F) && isempty(F.refs) && _no_list(:pointwise_join)
    return _list_nest!(b, _LaneNest(S.out_refs, S.lo, fill(1, length(S.dims)), S.dims, _recurrence_slots(S), S.body, F))
end

# The slot of each cell of the sweep's frame, the first axis fastest.
_recurrence_slots(S::_RecurrenceSweep) = Int[
    S.base + sum(i * s for (i, s) in zip(I, S.strides); init = 0)
        for I in Iterators.product((0:(n - 1) for n in S.dims)...)
][:]

# A recurrence's read of itself. Only a position known at build that the list
# already holds has a value here; any other keeps the program's sections, where
# the read faults when it is taken (`_eval_recur_gather`).
function _list_self_read!(b::_ListBuild, fr::_ListFrame, g::_RecurGather, children, ev::F) where {F}
    slot, c = g.base, 0
    for (d, ch) in enumerate(children)
        i = _list_sub!(b, fr, ev(ch))
        i isa Union{Int, _LaneAt} || _no_list(:self_read_at_run_time)
        a, n = i isa _LaneAt ? (i.a, i.c) : (i, 0)
        (g.lo[d] <= a && a + n * (b.C - 1) < g.lo[d] + g.dims[d]) || _no_list(:self_read_out_of_frame)
        slot += (a - g.lo[d]) * g.strides[d]
        c += n * g.strides[d]
    end
    haskey(b.stored, slot) || _no_list(:self_read_before_its_step)
    return _list_slot!(b, slot, c)
end
