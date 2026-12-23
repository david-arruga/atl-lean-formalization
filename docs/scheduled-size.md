# Size of the scheduled witness

[Coverage candidate](coverage-review-5.md#size-of-the-scheduled-witness) · [Lean bound](../ATL/Satisfiability/ScheduledSize.lean) · [Empty-agenda check](../checks/ScheduledSize.lean)

Let R be the number of rows surviving type elimination and E the number of
eventualities in the agenda. The scheduled carrier is represented by
`Fin R × Fin (max 1 E · max 1 R)`, so its explicit count is

`R · max(1,E) · max(1,R)`.

Acceptance supplies R > 0. For a decoded formula with L syntax nodes, the
existing closure and type bounds give E ≤ 4L and R ≤ 2^(4L). Since every
formula has L ≥ 1, the inert agenda used when E = 0 still satisfies
`max(1,E) ≤ 4L`. Hence the constructed satisfying witness has at most

`4L · 2^(8L)` states.

`satisfying_witness_bound` transports the arithmetic estimate to the actual
state satisfying the accepted input. The theorem counts carrier states. It
does not bound the binary transition table, actions, or construction time, and
it makes no optimality claim.
