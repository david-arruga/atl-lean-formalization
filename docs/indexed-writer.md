# Indexed endpoint writer

[Catalogue](../THEOREM_CATALOGUE.md#indexed-endpoint-instructions) · [Verification](../PROGRESS.md#indexed-writer-checkpoint) · [Previous writer](direct-endpoints.md) · [Graph programs](strategic-worklist.md)

## Target and model

[AHK02 §5.1, Proposition 5.1 and Theorem 5.2](../BIBLIOGRAPHY.md#ahk02) reduce the upper bound to linear work per subformula, using invariance and reachability games. [LMO08 §3.1](../BIBLIOGRAPHY.md#lmo08) distinguishes the explicit representation. Our implementation counts joint profiles including repeated destinations. The proof uses the original grammar, pure strategies with perfect information and state-history recall, and strong until with a possible witness at time zero.

Write q for states, k for players, m for total profiles and N for decoded formula nodes counted with multiplicity. On a well-formed game, q and N are positive and q ≤ m. [IndexedAnswer.semantic](../ATL/Complexity/IndexedAnswer.lean) covers the entire grammar and any state. The clock may exceed the proved budget. [IndexedAnswer.agree](../ATL/Complexity/IndexedAnswer.lean) also recovers the complete Boolean region and preserves all output positions from q onwards.

The input to this theorem is the indexed dense table and the already compiled postorder array of instructions for the formula. Its endpoint, stack and output banks may contain arbitrary old words. The path assumes disjoint logical banks, stored row sizes, constant-time indexed access, constant-time bounded arithmetic including multiplication, and available storage. The [instruction model](../ATL/Complexity/WordISA.lean) bounds operands and results of live instructions. The scheduler uses an inclusive bound Nq + N + 8m + k + 1. This bound concerns the operands it checks. For instance, an atom column is selected by a supplied view, so representing its identifier is a separate obligation.

## A source row

1. [GuardCode](../ATL/Complexity/GuardCode.lean) sets a constant for X and G. For U it subtracts one from the stack height, loads the reference, multiplies by q, adds the state number and loads one bit. The reference is live and points below the current formula row. [IndexedTransfer](../ATL/Complexity/IndexedTransfer.lean) discharges this requirement from the actual stack. The graph solver obtains the goal from the next slot down.
2. [WidthCode](../ATL/Complexity/WidthCode.lean) scans the reversed directory by increasing address. Each selected player contributes a factor to the product. Empty directories yield width one. The final comparison costs one instruction even when the scan is empty.
3. [WalkCode](../ATL/Complexity/WalkCode.lean) runs a depth-first traversal. Remaining height n addresses the directory at n−1. Frames use positive indices and hold a rank and a digit. Before descent, the two frame stores precede any change to the rank. A selected player with radix d and digit i changes rank b to bd+i. Unselected digits still generate children. Returning restores the parent's rank and increments the saved digit. [RowPrograms.walk](../ATL/Complexity/RowPrograms.lean) works from arbitrary frame contents. [RowWriter](../ATL/Complexity/RowWriter.lean) passes the actual frame banks to the next row.
4. [RowExit](../ATL/Complexity/RowExit.lean) increments the source number and adds the retained width to the first free vertex. The initial free vertex is q. The next row receives the remaining profile count and both updated endpoint banks.

For U, a false guard redirects the second edge to the source. A source satisfying the goal is already a winning target. At other false-guard sources the return cannot create a first visit to a goal. This realises the previously proved guarded game semantics while retaining both occurrences, even at a goal with false guard. AHK02 describes restriction to guard or goal states. The present construction keeps the original state numbering and handles all profiles uniformly.

## Exact effects and traffic

Let r be the global number of profiles left, h the position within the source row, B the first free vertex on entry and b the current rank. The leaf has 0 < r ≤ m and h is strictly below the stored successor length. The proposal is v = B+b.

| Address | Key | Value |
|---|---|---|
| m+r | source | v |
| r | v | successor at h if enabled, otherwise source |

[WalkLeaf.leaf](../ATL/Complexity/WalkLeaf.lean) proves ten instructions from a zero-height descent to the return label. It increments h and decrements r in both branches. The two addresses are distinct and in 1 through 2m. [WalkLeaf.slots](../ATL/Complexity/WalkLeaf.lean) gives both pairs and preserves every other slot. [RowTrace.path](../ATL/Complexity/RowTrace.lean) derives exactly the same ordered pair of banks as the specification on all rows, with the original contents outside the two slices. The executable controller never enumerates the specification's lists.

Final memory cannot determine how often a word was accessed. [WalkTraffic](../ATL/Complexity/WalkTraffic.lean) decodes the actual instruction at each tick. For endpoint stores the running potential is four times h plus the number of stores already issued for the current leaf. For successor reads it is h plus an indicator for the interval after the load and before incrementing h, all multiplied by the guard bit. Each step increases the corresponding potential by exactly the instruction fee, including zero on a stopped state. [RowTraffic.exactTransfers](../ATL/Complexity/RowTraffic.lean) specialises both identities to first halt. A row of volume v executes exactly 4v endpoint stores and either v or zero successor reads. Directory, frame, guard and mask accesses are charged in time and excluded from these two specific counters.

## Accounting

| Part | Upper bound in ticks |
|---|---:|
| Row dispatch, guard, four returns and two exit instructions | 12 |
| Width for d active entries, including the final test | 7d + 1 |
| Traversal, at most eleven instructions per old transition | 88v |
| Complete row, since d ≤ v and v ≥ 1 | 108v |
| Complete writer, including the terminal row test | 108m + 1 |
| Graph call from completed banks | 288m + 58 |
| One formula occurrence including fetch and two handoffs | 396m + 62 |

[RowStep.path](../ATL/Complexity/RowStep.lean) composes all four calls. [IndexedExpansion](../ATL/Complexity/IndexedExpansion.lean) also covers the cheaper pointwise branches. [IndexedPath.path](../ATL/Complexity/IndexedPath.lean) adds q(k+2)+1 setup transitions, the final fetch, two phase changes and 5q+4 projection steps. For first halt T, [IndexedBounds](../ATL/Complexity/IndexedBounds.lean) proves

    q(k+2)+1 ≤ T ≤ qk + 7q + 8 + (396m+62)N
                   ≤ qk + 473mN ≤ (k+473)mN.

The lower bound uses the compulsory preparation path for this driver. It applies even to atoms. With k fixed, the last expression is linear in mN for this mixed transition model. The constants depend on the implementation and proof allowances. For variable signatures, retain qk separately. Forced menus can make k large even at one profile per state.

**Scope of this stage.** See the [subsequent indexed bound](ahk52.md) for MC-005. The row programs execute individual word instructions. Row dispatch, port binding, formula fetch, handoffs and dense preparation still include controller operations. The cost of building code, masks, label views and allocating storage needs a complete access contract. The clock is an external proof allowance. This analysis gives no bound on Lean runtime for functional banks. The [binary classification](explicit-completeness.md) uses a separate machine and size convention.

## Subsequent refinement

[Menu preparation and reuse](menu-preparation.md) replaces the dense setup blocks above. Its comparison theorem keeps the same formula and projection suffix. The new separation result applies to that unconditional dense scan.
