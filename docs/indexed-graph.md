# Indexed graph programs for explicit ATL

[MC-005](../THEOREM_CATALOGUE.md#indexed-graph-programs) · [Earlier event measure](sparse-regions.md) · [Cost model](model-checking-plan.md#charge-each-operation) · [Checks](../PROGRESS.md#indexed-graph-checkpoint)

## Input and sharing

Let q be the number of states, k the player count, p the atom count, m the total number of full joint profiles across all states and ℓ the number of nodes of the original formula. Every local menu is positive. Each state therefore contributes at least one transition, even if it has no nontrivial actions.

[SharedTable.Dense](../ATL/Complexity/SharedTable.lean) contains menu vectors, label vectors and successor arrays in joint-profile order. The specification **dense** constructs them from a game with function-valued transitions. **cell** proves the address of every joint move using its mixed-radix rank. The intended indexed input already contains the arrays. Generating every joint function is outside this input convention.

[DirectoryScan.compile](../ATL/Complexity/DirectoryScan.lean) keeps the labels and successor arrays and filters out forced menu positions once. Each retained entry keeps its original mask address. The proof counts qk menu tests. For an all-forced row the directory is empty and the row still produces one rank. [SharedArena](../ATL/Complexity/SharedArena.lean) reuses the table at every strategic occurrence. An until guard controls the read at the same row position. Outside the guard the response is the source. Inside it the original entry is used. **GuardedRead.aligned** rules out missing entries for well-formed data. The equality with preparing a stopped game includes every repeated edge. Goal testing is independent of the guard.

[SharedGraph.next](../ATL/Complexity/SharedGraph.lean) uses the emitted vertex limit, avoiding another dense size computation. [SharedEval.agree](../ATL/Complexity/SharedEval.lean) links the shared evaluator to the previous sparse one. The final [WordEval](../ATL/Complexity/WordEval.lean) implements the graph operations below. All satisfaction statements assume tables representing the given game. They make no claim about malformed arrays. Malformed **binary words** are covered independently by [FullDecision](explicit-completeness.md).

## Indexed execution model

A bank is a random-access array of natural-number words. The specification models a write by changing one address. [WordPath](../ATL/Complexity/WordPath.lean) counts live transitions of a fixed program. The legal predicate for each program checks the addresses and data of its operations against an inclusive bound B. First halt follows from a path ending in a halted state. All intermediate states are live. The bank representation by functions is a mathematical model of indexed update. Runtime of a chain of Lean closures is not evidence for a constant-time array write.

For an arena with V vertices and E edge occurrences, the graph programs use B = V+E, at most 4m. This bound concerns addresses and data of the proved paths. It excludes the external proof clock, the original dense input, formula storage and global allocation offsets. Bank identity is fixed by the control. Address zero is a valid vertex and serves as a null link only in the separate occurrence namespace.

### Adjacency

[EndpointBanks.Holds](../ATL/Complexity/EndpointBanks.lean) places the last edge at slot one and the first edge at slot E. This is a precondition for the timed index calls. Two arrays supply endpoints. Swapping their roles exchanges outgoing and incoming rows. The executable adapter reverses the numeric list once to obtain this convention.

The [index machine](../ATL/Complexity/IndexKernel.lean) resets the heads and degrees, then visits slots one through E. Each installation reads a key and value, puts the previous head in the new link field, saves the item, updates the head and increments the degree. Each step accesses at most one bank cell. One direction takes exactly 3V+11E+2 transitions including the last test. Two directions may start in arbitrary storage. No unused link or item is read.

[IndexMemory.Chain](../ATL/Complexity/IndexMemory.lean) requires strictly decreasing positive links until zero. This ensures termination and keeps every pointer within the initialized prefix. [IndexBuild.correct](../ATL/Complexity/IndexBuild.lean) recovers the exact lists of the reference graph. In particular a pair of identical edges still has two slots. [IndexScan.row](../ATL/Complexity/IndexScan.lean) reads a degree and enumerates a row of length d in 4d+3 transitions. Its trace records emissions in reverse chronological order.

### Temporal worklist

[CounterKernel](../ATL/Complexity/CounterKernel.lean) executes one fixed-size block per transition. These blocks include multiple indexed operations. A pop can read a vertex, flags, counts and a head and reserve stack space. A notification reads one link and item, decrements a pending count and writes one stack entry. The branch and counter update are explicit in the transition. No block traverses a variable-length list. Owner and target tests assume indexed bits.

The stack top has the largest occupied address. When a vertex is marked, reserve its entire incoming degree above the remaining stack. Fill these slots in descending order while walking its incoming links. This gives exactly the reference list followed by the old tail. A repeated predecessor receives multiple decrements and multiple stack entries. A vertex already marked cannot expand again.

Write L for the live stack length, U for the number of unmarked vertices and R for the sum of incoming degrees of those vertices. The sets and sums are proof data. The machine never recomputes them.

* L+R bounds the largest stack address needed. Initially L = V and R ≤ E.
* L+2R+U pays for the run. A skipped pop removes one unit. An expansion of degree d removes one pop, adds d pending entries, removes at least d remaining visits and deletes one unmarked vertex. The drop is at least d+2, paying for the pop, d notifications and the end test.

[CounterTrace.trace](../ATL/Complexity/CounterTrace.lean) proves this simulation against the original attractor. [CounterSolve.solveAll](../ATL/Complexity/CounterSolve.lean) includes initialization and the empty-stack halt. It returns the same marks as the verified counter solver in at most 3V+2E+2 blocks. [WordSolve.path](../ATL/Complexity/WordSolve.lean) includes both index passes. The executable wrapper may pad the halted configuration to the proved limit. This does not change marks.

### Strategic next

[WordFold](../ATL/Complexity/WordFold.lean) follows the linked row with an accumulator. Its interpreter stops at the null link even if fuel remains. A row of length d takes d+2 blocks. One pass over all vertices stores conjunctions. The second pass reads these stored bits at outgoing occurrences of original states and computes disjunctions. [GraphBudget](../ATL/Complexity/GraphBudget.lean) bounds the sum of the forward index and both scans by 5V+13E+2q+2 using multiplicities, even when many edges share a proposal.

## What is charged

| Component | Proved quantity |
|---|---|
| Dense filter | qk menu tests |
| Formula order | ℓ instructions, one per occurrence |
| Two index passes and one temporal solve | ≤ 9V+24E+6 combined transitions |
| Temporal specialization, V ≤ 2m and E = 2m | ≤ 66m+6 |
| X specialization | ≤ 38m+2 |

[SharedSchedule.compiled](../ATL/Complexity/SharedSchedule.lean) executes the right child first, so that the until guard is above its target. The emitter uses a suffix argument to avoid subtree appends. Every prefix succeeds, leaves at most one frame per executed instruction and has a continuation returning exactly one root vector. [SharedCosts.accounted](../ATL/Complexity/SharedCosts.lean) charges qk tests, one dispatch and q result cells per occurrence, and a common graph budget per strategic instruction. The sum is at most qk+74mℓ. This ledger and the earlier 14mℓ count have overlapping charges and different units. Adding them does not prove a running time.

## Remaining refinement

MC-005 is partial. In particular the linear graph programs start from endpoint banks. The next step is a bounded writer from the active directory, indexed mask and successor arrays into those banks. Account for all rank generation, guard reads, temporary storage and offsets. Then integrate stack and result allocation, formula and input access, and the final projection under a common word-operation model. The number of graph blocks alone does not justify the complete bound of [AHK02, Theorem 5.2](../BIBLIOGRAPHY.md#ahk02).
