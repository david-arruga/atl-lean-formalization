# Sparse proposal ranks and all-state regions

[MC-005](../THEOREM_CATALOGUE.md#sparse-regions) · [Access model and open work](model-checking-plan.md#charge-each-operation) · [Verification](../PROGRESS.md#explicit-completeness-checkpoint)

## Why a second evaluator

The [one-tape decision](explicit-completeness.md) proves polynomial membership. The earlier [quadratic family](../checks/SweepSeparation.lean) rules out using its schedule of complete predecessor sweeps as a linear algorithm. [AHK02, Proposition 5.1 and Theorem 5.2](../BIBLIOGRAPHY.md#ahk02) instead suggest a proposal and response arena and a game solution for each temporal occurrence. The library already has the semantic reduction and a counter worklist. Its old numbering enumerates and searches a list of vertices. We need consecutive addresses without these searches.

## Dense addresses without duplicate removal

A state s has D full profiles. Give outsiders effective radix one and digit zero. The product P of effective radices counts the proposals. The coalition's mixed-radix rank is evaluated with the last player varying fastest. [ProfileInverse](../ATL/Complexity/ProfileInverse.lean) inverts this order by division and remainder. [ProposalRank.agree](../ATL/Complexity/ProposalRank.lean) characterizes equal ranks by agreement on members. The empty coalition has just rank zero. The grand coalition uses the original row order.

[ProposalFiber](../ATL/Complexity/ProposalFiber.lean) splits a full profile into a pair of ranks for the two sides. Merging and splitting are mutual inverses. The compatible profiles of a proposal form a duplicate-free list of length D/P. Distinct actions remain distinct even when they lead to the same state.

[ProposalBlocks](../ATL/Complexity/ProposalBlocks.lean) places these intervals consecutively after the q state vertices. [ProposalMove](../ATL/Complexity/ProposalMove.lean) connects the projected digits to the semantic type of a coalition move. [DenseArena](../ATL/Complexity/DenseArena.lean) proves the resulting bijection. There are at most 2m vertices for m full transition entries. [DenseEdges.relabel](../ATL/Complexity/DenseEdges.lean) proves equality with the old numbered edge list after an explicit renaming, including order and parallel occurrences. The inverse lookup and reference numbering serve the proof. [ProposalOrigin](../checks/ProposalOrigin.lean) proves that identifying proposals across different sources by local rank alone can falsify the X test at the start state.

## Producing ranks from an active directory

[ActiveMenus](../ATL/Complexity/ActiveMenus.lean) keeps every menu of size at least two with its original player address. This choice is independent of the mask. For h retained digits, 2ʰ ≤ D. A table of forced actions retains no digits and still has one leaf.

[RankStream.emit](../ATL/Complexity/RankStream.lean) branches over the retained digits in player order. At a member with radix r and action j it extends the partial rank b to br+j. At an outsider it branches without changing b. A right fold prepends to the returned suffix, so the resulting list has the canonical order. The proof concerns the order of the list, without requiring the interpreter to evaluate branches from left to right. There is no stride table. Every non-leaf has at least two children. Counting the root and every recursive prefix gives at most 2D−1 visits. [RankPeak](../ATL/Complexity/RankPeak.lean) bounds the partial ranks and digit multiplication intermediates. [ProposalStream](../ATL/Complexity/ProposalStream.lean) proves the output is precisely the projected rank of each entry in the original order.

[SparseArena.build](../ATL/Complexity/SparseArena.lean) takes the prepared rows, a mask and the first free proposal address. It carries the block offset forward and emits two lists. The first pairs each source with a proposal. The second pairs the same proposal with the corresponding successor. [SparseEdges.exact](../ATL/Complexity/SparseEdges.lean) proves ordered equality after forgetting index proofs. In particular the zip loses no entries on prepared data. All endpoints are below the returned limit.

## One vector per occurrence

The reference worklist initially queues vertices in numeric order. Changing numbers can change the order of expansion. [WorklistMap.iso](../ATL/Complexity/WorklistMap.lean) transfers final marks using closure and induction in both directions. The proof preserves targets, ownership and successor membership. It requires no equality of operational traces.

* X stores a conjunction for each vertex before taking a disjunction over each original state's outgoing occurrences. Shared proposals do not trigger repeated universal scans.
* G complements the responder's attractor to unsafe original states. The responder observes the proposed move. This fact does not supply a uniform strategy for the complementary coalition in the simultaneous game.
* Strong U solves reachability with every transition outside the guard redirected to its source. Targets are still tested there. A goal with a false guard is an immediate success.

[SparseEval.semantic](../ATL/Complexity/SparseEval.lean) proves statewise satisfaction for all formulas on a game input. **agree** equates the entire result vector to that of the q-round evaluator.

## What the factor 14 counts

[SparseWork.bound](../ATL/Complexity/SparseWork.lean) bounds an explicitly defined event measure by 14mℓ for ℓ decoded syntax nodes. Its definition is a mathematical accounting function, not an instrumented time measurement of Lean evaluation.

| Events at one occurrence | Bound |
|---|---|
| Rank-prefix visits, retained digit records, emitted edges and vertex slots | 2m + m + 2m + 2m |
| Temporal propagation over incoming occurrences and queue pops | 2m + 4m |
| Alternatively, full adjacency lengths for both X passes | 4m |
| Result cells for the occurrence | q ≤ m |

The bound applies to these counts only. **Scope of this stage.** See the [subsequent indexed bound](ahk52.md) for MC-005. In particular the executable specification can reconstruct rows from function-valued tables and enumerate full profiles. The event measure does not pay for this reconstruction, repeated computation of widths, general vector updates, or all memory and control operations. A dense input with many forced players still costs time to read. A count of two edges per row does not establish a linear implementation of the incoming index.

The [shared-table refinement](indexed-graph.md) now keeps the prepared data across formula occurrences, uses the emitted limit for X, redirects guarded reads and builds indexed incoming and outgoing rows. It proves bounded graph runs including stack and counter updates. The remaining obligations concern the endpoint producer and complete word-operation accounting under the [dense and sparse contracts](model-checking-plan.md#charge-each-operation).
