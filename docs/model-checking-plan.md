# Explicit model checking from input to truth region

[Roadmap](../ROADMAP.md) · [MC-001–013](../THEOREM_CATALOGUE.md#model-checking) · [Encoding proposal](implementation-contracts.md#a-reproducible-encoding-proposal)

This is the proof plan for [AHK02 §2.1 and Thm. 5.2](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=24). It covers setup, one shared result per strategic occurrence and the full formula traversal. The [sparse evaluator](sparse-regions.md) implements proposal numbering and formula composition. Selected event counts are verified. The [shared-table refinement](indexed-graph.md) adds indexed graph programs. The [direct writer](direct-endpoints.md) adds the endpoint banks, indexed instructions and child storage. [The X program](strategic-next.md) refines the forward index, both X sweeps and the final projection. The [strategic worklist and Boolean instructions](strategic-worklist.md) cover the remaining formula branches. The [indexed writer](indexed-writer.md) covers guard, width, traversal and row exit with explicit frame reuse. The [dense scan and reusable directory](menu-preparation.md) account for menu preparation. The [formula compiler](formula-fetch.md) materialises mask rows and the fetch program uses their addresses. The [flat program](label-addressing.md) includes the address calculation and key load. [AHK52](ahk52.md) charges all live word and handle steps. A concrete allocator or native cost theorem would require further work. The [existing audit](audit-2026-12-13.md#findings) explains why current solver event counts alone cannot close MC-005.

## Two statements to prove independently

**MC-006 and MC-008.** [The full decision and classification](explicit-completeness.md) are verified for the binary language. The one-tape solution uses the q-round schedule. The independent indexed statement below is proved in [AHK52](ahk52.md).

**MC-005.** Evaluate the entire truth region in $O(m\ell)$ indexed operations under specified access assumptions. Here m counts profile entries with multiplicity and ℓ counts nodes in the original syntax tree. Seriality gives $1\le q\le m$ for a pointed game. Begin with a fixed proposition alphabet and fixed player set for the dense table implementation. For a varying player set, expose the setup cost of reading a dense menu directory and masks. The construction below also targets $O(m\ell)$ on a prepared table for variable k, given direct indexed access to mask entries and only nontrivial local menus. No bound on a dense bit string is inferred from this access model.

The [quadratic family](../checks/SweepSeparation.lean) proves that the q-round evaluator cannot establish MC-005. The [full-profile rank](../ATL/Encoding/ProfileRank.lean) addresses a successor. The projected coalition rank below has a different domain.

## Number each proposal without searching

For state s let $r_i$ be the positive number of moves of player i. Let $D_s=\prod_i r_i$ and $P_s=\prod_{i\in A} r_i$. There are $D_s$ entries at s, and $P_s$ different proposals for the current coalition A. Assign the original states indices 0 through q−1. For a full profile x, assign its projected proposal the index

$$
q+\sum_{t<s}P_t+\sum_{i\in A} x_i\,\prod_{j>i,\ j\in A} r_j .
$$

Local indices start at zero. An empty product is one. For the empty coalition the rank is zero and there is exactly one proposal per state. For the grand coalition the rank is the lexicographic row number. A menu of size one has no effect on a rank.

[ProposalFiber](../ATL/Complexity/ProposalFiber.lean) proves the decomposition into proposal and reply ranks by mixed-radix division. Then each full profile belongs to exactly one proposal, all proposals occur, and two profiles share a rank at the same state exactly when they agree on the coalition. Each proposal occurs $D_s/P_s$ times. The total vertex count is $q+\sum_sP_s\le 2m$. This avoids the sequential [eraseDups and idxOf](../ATL/Model/NumberedArena.lean#L11) in the reference numbering. [DenseEdges.relabel](../ATL/Complexity/DenseEdges.lean) supplies the explicit relabelling theorem.

### Variable player count

The following carry-based design is an alternative. The [verified stream](sparse-regions.md#producing-ranks-from-an-active-directory) uses prefix traversal and Horner arithmetic without a stride table. Both approaches require a prepared directory.

Read the dense menu directory once and retain each nontrivial pair (player index, radix) in order, together with the starting offset of the state's transition table. At state s there are at most $\log_2 D_s$ such pairs, including zero pairs when $D_s=1$. Their total is at most m. Compute proposal strides by a reverse pass with the current indexed mask. Nonmembers have stride zero. Record the offsets with a prefix sum.

Stream the full rows in the order of [jointProfiles](../ATL/Model/FinitePredecessor.lean#L101), last digit fastest. Maintain the projected rank. Adding one to a digit adds its stride. Resetting it to zero subtracts its old contribution. Skip radix-one digits. Counting a final carry back to zero, the number of digit changes is bounded by

$$
D_s+D_s/2+D_s/4+\cdots < 2D_s
$$

because every active radix is at least two. The actual row loop also pays one visit per profile, including when there are no active digits. The [finite check](synthesis-checks.md#proposal-numbering) compares these ranks to direct tuple projection.

## Charge each operation

Use word indices large enough for counts, offsets and storage addresses, including the formula and masks. Assume constant-time indexed reads, writes, tests and arithmetic on in-range words. Products for strides and offsets can be precomputed once per active coordinate. The proof must track the maximum intermediate value, or use checked arithmetic. In-place updates need a costed implementation or a refinement theorem. The mathematical semantics of a Lean vector update does not supply that bound.

| Step | Work in indexed operations | Correctness obligation |
|---|---|---|
| Dense input preparation | $O(qk+qp+m+\ell+kt)$ for k players, p atoms and t strategic occurrences | Read each menu, label, profile output, constructor and explicit mask. Prepare active menus and region addresses once. |
| Atomic and Boolean nodes | $O(q)$ per node | Tabulate truth directly, negate or combine existing child regions. |
| Strategic X | $O(m)$ per occurrence | For each proposal conjoin the truth bits of all completions. Disjoin the proposal results per original state. Compare with [cpreBool_correct](../ATL/Model/FinitePredecessor.lean). |
| Arena for G or U | $O(m)$ per occurrence | Produce one original-to-proposal edge and one proposal-to-successor edge per full profile. Preserve all repetitions. Prove agreement with [arenaEdgeList](../ATL/Model/FiniteMoveArena.lean#L43) up to renumbering and ordering. |
| Incoming rows and degrees | $O(m)$ per arena | Initialize at most 2m vertices. The [linked implementation](indexed-graph.md#adjacency) initializes heads and degrees and fills one slot per occurrence in each direction without forming prefix offsets. Match [build_counts](../ATL/Game/AttractorCounters.lean#L41). |
| Solve and project | $O(m)$ per arena | Initialize queue and counters, propagate at most 2m incoming visits and perform at most 4m pops, then read the q original-state marks once. |
| Formula traversal | $O(\ell)$ scheduling plus the above work | Process children before parents. Materialize each node once, including nested strategic operands. Return the root vector. |

Thus the combined target on dense **word** tables is $O(qk+qp+kt+m\ell)$, which specializes to $O(m\ell)$ for fixed k and p. With a fixed alphabet and a prepared sparse menu directory, the main pass costs $O(m\ell)$ even for variable k given addressable masks. With one state, a single profile and many forced players, reading a dense menu alone costs k. State which version is proved. A theorem for the main pass must keep its input assumptions visible.

### Objective-specific checks

- **G.** Only unsafe original states are targets in the responder's attractor. Original nodes require all outgoing occurrences, pending nodes require some. Complement the resulting marks on original states. The responder observes the proposed move in the arena. This does not imply a uniform strategy for the complementary coalition in the simultaneous game.
- **U.** Use [stopOutside](../ATL/Model/NumberedUntil.lean#L8) while streaming the transition table. Replace the successor by the source where the guard fails and leave menu counts unchanged. Targets are still tested on all original nodes, including a target where the guard is false at time zero. Original nodes require some outgoing occurrence, pending nodes require all.
- **Both.** The current [solve_spec and solve_work](../ATL/Game/IndexedWorklist.lean#L95) separate semantic correctness and queue balance. The indexed replacement may choose another visitation order. Prove the same least attractor and the same bounds for that order, or reproduce the existing lists. Do not equate exact event traces across order changes. A point query must read a stored region, never repeat the solve.

### Exit tests

Use a chain with one profile per state, mixed singleton and nontrivial menus, the empty and grand coalitions, repeated target states, a guard false at an immediate goal, an all-unsafe loop and the simultaneous matching game. Compare **every** original-state entry with the reference evaluator. Record construction costs separately from solver counts. The final theorem must quantify over formulas and games, state the access model and cover output extraction. The independent [fixed-query reduction](machine-choice.md#polynomial-time-to-explicit-model-checking) supplies hardness for the bit-language theorem.

## Formula input contract before the fetch refinement

The [instruction parser](../ATL/Encoding/Instructions.lean) already proves that loading a well-formed prefix payload yields the reverse of its constructor sequence. [SharedSchedule.order](../ATL/Complexity/SharedSchedule.lean) proves the same order for the formula traversal, and [RegionRoot.length](../ATL/Complexity/RegionRoot.lean) fixes the instruction count N. These are specifications for a future indexed fetch proof. The code used by [MenuSchedule](../ATL/Complexity/MenuSchedule.lean) still receives a whole instruction as one array entry.

The design goal was to separate the logical row index i from the prefix address N−1−i. A prefix U(A,f,g) puts the goal g on the stack first and the guard f above it. Use distinct test regions for f and g since equal regions would hide a reversal. Include repeated occurrences to distinguish occurrence addresses from structural equality. A mask handle must recover the bit at the absolute player index stored by the [menu scan](menu-preparation.md). If a representation copies all k bits of each of t strategic occurrences, record kt explicitly. The existing query theorem assumes this interface is already supplied.

[PrefixImage](../ATL/Complexity/PrefixImage.lean) and [TreeMeasured](../ATL/Complexity/TreeMeasured.lean) now discharge the ordering and clock comparison above. The atom port has a separate access contract. For a row-major q by p label bank, the state index i and the atom a determine offset i·p+a. A flat implementation must bound the address as well as the bit it loads. The [tree clock](formula-fetch.md) still uses a supplied column view.

[LabelTime](../ATL/Complexity/LabelTime.lean) discharges this contract against the column schedule. [LabelBootPath](../ATL/Complexity/LabelBootPath.lean) adds optional linear conversion and handoff. The [pending subtree stack](compiler-stack.md) has a sharp capacity bound. Its operations still require an explicit storage contract.

## Discharge of the indexed contract

[The indexed time audit](ahk52.md) records the correspondence to AHK02 and both entry conditions. The indexed evaluator takes a prefix image directly and has no compiler stack. The dense theorem uses a constant-cost operation on a bounded number of subtree references. A physical array implementation of that stack remains a separate refinement.
