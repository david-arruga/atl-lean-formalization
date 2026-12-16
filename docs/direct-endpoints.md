# Direct endpoint production and stored truth regions

[Model checking plan](model-checking-plan.md) · [Graph programs](indexed-graph.md) · [Evidence](../PROGRESS.md#direct-writer-checkpoint)

## Question and source

Can we supply the endpoint banks required by the indexed worklist in linear work per temporal occurrence, even when many players have no choice? [AHK02 §5.1, Theorem 5.2](../BIBLIOGRAPHY.md#ahk02) uses one linear game computation per subformula. [LMO08 §3.1](../BIBLIOGRAPHY.md#lmo08) treats explicit concurrent game structures. The layout, machines, constants and proofs here are repository refinements. The binary language has its own [P-completeness proof](explicit-completeness.md).

Let q denote the number of states, k the number of players, m the total number of joint profiles across states, counting repetitions, and ℓ the number of syntax nodes. Positive menu sizes give q ≤ m. We assume dense indexed menu rows, constant-time access to the labels and mask entries and successor arrays in joint-profile order, with their lengths available. The [input specification](../ATL/Complexity/SharedTable.lean) describes this representation by a function of a well-formed game. Materialising that representation from a succinct rule or a binary string is outside the charge. The formulas use the reference grammar and pure strategies of [SCOPE](../SCOPE.md).

## Preparation

[DenseSetup.path](../ATL/Complexity/DenseSetup.lean) gives exactly q(k+2)+1 transitions with data bound m+k. Each row has a dispatch, k descending menu positions and an exit that adds the stored successor length to m. The final dispatch halts. [DenseMachine](../ATL/Complexity/DenseMachine.lean) appends only entries with radix at least two, keeping the absolute player index. The reverse order puts the first active player at address h, where h is the active height. Each array uses zero-based physical positions, so address n reads position n−1. The proof uses the positive-product bound on every menu. No loop computes all joint moves.

The array model presumes reserved storage for q handles and up to k entries per row. The theorem counts a reservation as part of a dispatch. It does not derive an allocator cost or assert that compiled Lean implements persistent array updates in constant time.

## Two occurrences per profile

At zero-based profile occurrence i in global row order the remaining count is r = m−i. A leaf writes the following four endpoint words for state s, proposal offset b and local projected rank j.

| Slot | Key | Value |
|---|---|---|
| m+r | s | b+j |
| r | b+j | stored target if the guard holds, otherwise s |

[EndpointPair.slices](../ATL/Complexity/EndpointPair.lean) protects earlier writes in **both** halves. The lower half starts at m, so a single argument about a decreasing upper bound would miss writes there. [EndpointWriter.outside](../ATL/Complexity/EndpointWriter.lean) preserves zero and all slots beyond 2m. [EndpointWriter.holds](../ATL/Complexity/EndpointWriter.lean) recovers the exact list of bounded endpoints expected by both index passes. No distinctness assumption is used. Even when all profiles share one proposal and one response, the degrees still count occurrences.

For example, consider one row of two binary players, mask selecting the second player, and one original state. The projected ranks are 0,1,0,1. With m = 4 and b = 1, high slots 8,7,6,5 hold edges from state 0 to vertices 1,2,1,2. Low slots 4,3,2,1 hold the four respective return edges. With no active digit the unique rank is zero and the two slots are 2 and 1.

## Bounded traversal

[PrefixWidth.path](../ATL/Complexity/PrefixWidth.lean) multiplies the selected radices in h steps. [PrefixTrace.walk](../ATL/Complexity/PrefixTrace.lean) traverses the prefix tree with an explicit pair of saved words per live level. A selected digit i of radix d replaces rank j by jd+i. An unselected digit branches d ways with the same rank. The invariant bounds (j+1) times the remaining volume by the row size. It also bounds the successor position, remaining capacity and every mask address. A subtree restores all frames above it, even with arbitrary old stack contents.

The inner cost C is 1 at a leaf and d(C′+2)+2 at an internal node with suffix cost C′. [PrefixMachine.linear](../ATL/Complexity/PrefixMachine.lean) bounds C+2 by four times the prefix count. Omitting forced digits makes the prefix count strictly less than twice the volume. Including dispatch, width scan, exits and final return gives h+C+4 per row and [at most 10m+1 transitions](../ATL/Complexity/EndpointWriter.lean) overall. The path uses inclusive word bound 8m+k. Its external fuel is a proof clock. A leaf is a fixed block containing multiple accesses, including two key and two value writes.

The cursor advances at every leaf, including a redirected response. A guard false at a goal preserves success at time zero. Redirection restricts subsequent progress from non-goals. [EndpointRegion](../ATL/Complexity/EndpointRegion.lean) uses one forward index for X and both directions for G and strong U. Agreement reuses the all-state theorems with the exact emitted vertex limit. The lists of ranks and edges in the proof never serve as input to the writer.

## Stored children

[RegionProgram](../ATL/Complexity/RegionProgram.lean) takes indexed child-before-parent code. The right child runs first, placing the left operand above it for U. Instruction r fetches its operands through a stack of row numbers. It computes a result and writes q bits at addresses rq through rq+q−1 before installing the new stack entry. A popped row can still supply its guard throughout the operation. [RegionAddress](../ATL/Complexity/RegionAddress.lean) bounds the earlier reads and next stack slot. [RegionHistory](../ATL/Complexity/RegionHistory.lean) proves that every completed row contains only zero or one, even when the initial banks are dirty. This layout uses qℓ result slots and at most ℓ stack slots.

[RegionRoot.agree and semantic](../ATL/Complexity/RegionRoot.lean) connect the root to the reference vector and state satisfaction. The result holds for every well-formed game input and formula of compatible signature. Arbitrary malformed schedules are outside this statement.

## What the bill means

[RegionCharge.accounted](../ATL/Complexity/RegionCharge.lean) follows the actual scheduler states. It charges setup once, q+1 per instruction for copying and dispatch, an extra writer allowance 10m+1 and graph allowance at most 66m+6 on temporal instructions, and q for projection. The resulting bound is

$$qk+3q+1+85mℓ.$$

This is a sum of selected charges. The scheduler has ℓ **macro steps**. Each can invoke whole subprograms. A copy path takes q steps given its bit source. A graph allowance covers the graph programs described [here](indexed-graph.md#what-is-charged). A uniform bound in primitive word operations still needs a refinement of those calls, including the evaluation of their arguments and all auxiliary storage. In particular a function-valued bit source cannot be assumed free merely because the copy path calls it once per bit.

For fixed k the displayed expression grows at most linearly in mℓ. For variable k the qk setup term can dominate, even for one state with one profile. Indexed masks are assumed available without copying k bits per occurrence. See the [subsequent indexed bound](ahk52.md) for MC-005. A subsequent [primitive X program](strategic-next.md) covers the two passes, their temporary vector and root readout. A common accounting model still needs the other calls, guard and label access, code and mask representation, allocation and control transfers.

## Sharing and executable checks

An early draft returned a function-valued bank from the copy loop and a bit function directly from instruction evaluation. In Lean 4.33.1 the generated C accepted the queried index as an extra argument. The corresponding body ran the entire copy or graph operation at lookup time. The extensional proof alone could not detect this change in work. The initial mixed fixture was interrupted during investigation.

The checked implementation obtains a register from [RegionBank.collect](../ATL/Complexity/RegionBank.lean) before extracting its field. [RegionInstruction.Source](../ATL/Complexity/RegionInstruction.lean) distinguishes a pointwise Boolean operation from a stored temporal vector and its complement. [EndpointRegion.solve](../ATL/Complexity/EndpointRegion.lean) obtains the counter state before projecting marks. These choices preserve the earlier all-state result.

To inspect the implementation after building, look in `.lake/build/ir/ATL/Complexity/`. In `RegionInstruction.c` check that the step calls compute before constructing the bit reader passed to push. In `RegionStack.c` check that push calls collect before selecting the bits. In `EndpointRegion.c` check that solve runs the counter before constructing its projection. The generated names depend on the toolchain. This inspection and the finite runs are experimental evidence. Functional updates may still form long chains of closures. A theorem about a word machine needs its own explicit access and call rules.

### Call-count experiment

We compiled [DirectBanks](../checks/DirectBanks.lean) against scratch copies of the generated C with a counter increment at entry to each named routine. The library sources and kernel checks were unchanged. We then repeated the run with only the older SharedCosts.blocks comparison removed from a scratch copy of the diagnostic. Both runs reported identical endpoint and truth counts.

| Entry | Full diagnostic | Without older comparison |
|---|---:|---:|
| DenseSetup.setup | 366 | 366 |
| RegionInstruction.compute | 1,816 | 1,816 |
| RegionBank.collect | 1,816 | 1,816 |
| EndpointWriter.run | 730 | 730 |
| EndpointRegion.next | 162 | 162 |
| EndpointRegion.solve | 404 | 404 |
| WordSolve.run | 1,940 | 0 |
| CounterSolve.run | 2,344 | 404 |

The nine formulas per mask contain 45 nodes, four X nodes and ten G or U nodes in total. Forty masks plus six forced formulas give 1,816 nodes and 566 temporal occurrences. The writer also serves 164 direct layout checks. The isolated route therefore gave one observed copy per node and one observed counter call per G or U occurrence. In the older comparison the function-valued WordSolve.run received a state argument for each projected bit. The masks cover 194 state positions in total, explaining the extra 10 × 194 calls. The earlier graph path theorem for a single call is unaffected. Reusing the older executable projection as a constant-time read of a stored solution would be unjustified.

To replicate, use the [native build procedure](staged-predecessor.md#reproducing-the-native-diagnostic) and count entries to the generated functions above, excluding wrappers and lambda helpers. Link the instrumented copies in place of their ordinary objects. In the second fixture retain the length and directory checks and omit the final conjunct involving SharedCosts.blocks. The numbers concern this fixture and toolchain. They give no asymptotic guarantee for compiled Lean code.
