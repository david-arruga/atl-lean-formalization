# A reusable predecessor query on the indexed stack

[Checkpoint](../PROGRESS.md#restoring-query-checkpoint) · [Earlier staged call](staged-predecessor.md) · [Design decisions](research-decisions.md#why-restore-the-selection)

## From a selected row to one Boolean

[RestoringQuery.semantic](../ATL/Complexity/RestoringQuery.lean) starts at an indexed X, G or strong U instruction at address i of a canonical game word of length N. The top report r represents a set P of states. The stack below r has fewer entries than the number of formula nodes, so the complete occupied stack fits the established capacity bound. The selected row s carries a single flag on a separate work component. The persistent component is the indexed stack, including the program and row marks. All other working cells are blank. See [ReturnPins.input](../ATL/Complexity/ReturnPins.lean) and [DirectoryCall.input](../ATL/Complexity/DirectoryCall.lean).

A fixed deterministic one-head machine returns true exactly when the coalition of this instruction can force P in one step from s. The final head is i and the final tape is the **same function on all integer addresses** for either Boolean. This includes the selection flag. The entire call costs at most 63(N+2)³ live ticks. For X, `nextBit` states agreement with the component of the vector requested by [CounterCriterion](../ATL/Complexity/CounterCriterion.lean). For G and U, r is the supplied iteration argument. There is no claim that one predecessor call evaluates either operator.

## Copying the top report

Let q be the number of states, M the total number of occupied stack cells including separators, and L = −3−M. The stack top occupies L through L+q−1, followed by its separator. Its work copy must occupy −q through −1. Each destination is M+3−q cells to the right of its source, at least four. These two intervals can intersect for a single long report.

[ReportEntry](../ATL/Complexity/ReportEntry.lean) pins the opcode, finds the blank at −3, walks left across all frames and turns at the first separator encountered from the left. [ReportTrip](../ATL/Complexity/ReportTrip.lean) carries one bit in its control from right to left in report order. It marks the source, walks right to the persistent delimiter, goes two cells farther to −1, finds the first unused work cell to the left, writes the bit, returns to the cursor and erases the cursor. A false bit occupies a cell. Separating source, cursor and destination allows overlapping addresses. No stack value changes.

For source number n, zero based, the round costs 2(M+3)−2n−1. Summing from n = q−1 down to zero and including entry and return gives the [exact identity](../ATL/Complexity/StackReport.lean)

```text
T + q² = 2i + 2M + q + 11 + 2(M+3)q.
```

This identity holds for any tail when the operator address is inside the word. The cubic estimate additionally uses M ≤ N(N+1) and q ≤ N. The proof of the copy itself does not require the global capacity assumption.

## Finding all boundaries

The following passes run before report extraction.

1. [DirectoryCall](../ATL/Complexity/DirectoryCall.lean) locates the size headers by walking left to −3 and advancing to zero. It skips the player count, uses the unary atom count to advance the row cursor by one label per unit, and puts a guard immediately before the menu. It returns to the instruction and repeats with the player count. Each unit now advances the cursor across an entire unary menu, including its terminating zero. This puts the stop at the first table entry A. The lists in [DirectoryFields](../ATL/Complexity/DirectoryFields.lean) index the proof only.
2. [BoundaryCall](../ATL/Complexity/BoundaryCall.lean) reads all three size headers. The next cell and the first row mark delimit the initial-state index. The menu stop identifies A. The first subsequent row mark or opcode mark identifies the exclusive table end B. For the last row B is the first opcode, which can equal i. The clock seed and the return pin then coexist on separate components. [BoundaryPositions](../ATL/Complexity/BoundaryPositions.lean) excludes false stops and handles the final row.
3. [ReportQuery](../ATL/Complexity/ReportQuery.lean) connects these passes to report extraction and the [staged search](staged-predecessor.md). The search finishes at A with the word and report still present on the work layer.
4. [WorkReset](../ATL/Complexity/WorkReset.lean) uses that contiguous copy to find the first blank at N. It clears the entire work interval back to −q, stopping just before it. [ReturnPins](../ATL/Complexity/ReturnPins.lean) keeps the opcode and selected row on an outer track. Rewinding right restores the selected flag, releases both pins and returns to i. This costs the same on acceptance and rejection.

| Phase | Ticks |
|---|---:|
| Remember selection and opcode at J and i | 2(i−J)+1 |
| Derive menu guard and stop | ≤ 2((N+1)(2N+3)+3N+9) |
| Derive header and table markers | 2i+11 |
| Stage report under the stack capacity bound | ≤ 5(N+2)³ |
| Earlier staged predecessor | ≤ 49(N+2)³ |
| Remove workspace from A via N | N−A+1+N+q+1 |
| Reinstate selection and return | i+q+2 |

The outer track has no additional work symbols. Its three possible symbols encode two pins and blank. The resulting product machine has 582 control states and 56,214,441 work symbols. These fixed sizes are checked in [the diagnostic](../checks/RestoringQuery.lean) and are not minimality claims.

## Moving the row flag

[RowTraversal](../ATL/Complexity/RowTraversal.lean) supplies separate calls, all starting and ending at i. Here J denotes the start of the destination record, before its labels.

| Call | Effect | Ticks |
|---|---|---:|
| `last` | Select the final row on blank work | 2(i−J)+1 |
| `previous` | Remove the current flag and select the preceding row | 2(i−J)+1 |
| `done` | Remove the flag from row zero and return false on blank work | 2i+7 |

These calls distinguish exhaustion from the result of a query. The harness composes them while retaining the returned tape. A single machine still has to collect the answers into a fresh output region, replace the correct stack frames and implement bounded fixed-point iteration. In particular, the current caller cannot overwrite the top report as it goes. Later rows can revisit states whose new answers have already been computed.

The bounds are local implementation results for MC-006. The explicit-game classification in [LMO08 §3.1](../BIBLIOGRAPHY.md#lmo08) and the indexed transition-time goal in [AHK02 Theorem 5.2](../BIBLIOGRAPHY.md#ahk02) refer to complete model checking.

## A failure of immediate overwrite

[RowOverwrite.mismatch](../checks/RowOverwrite.lean) gives a two-state regression. There is one player, one available action at each state and a transition in each direction. The only proposition holds at state 1. The input vector in state order is [false, true]. For strategic X with the player in the coalition, the correct vector is [true, false]. A descending sweep that immediately stores the answer for state 1 in the source vector first produces [false, false]. It then reads the new value of state 1 when evaluating state 0 and returns false at the designated start. [RowOverwrite.semantic](../checks/RowOverwrite.lean) verifies that the formula actually holds there. This rules out this particular update schedule. It does not rule out other ways of retaining the old values.
