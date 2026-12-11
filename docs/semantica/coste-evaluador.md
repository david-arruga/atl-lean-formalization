# Cost of the finite ATL evaluator

At state $s$, agent $a$ has $d_a(s)$ legal actions. Write $D_s=\prod_a d_a(s)$ and $m=\sum_s D_s$. An entry in the transition table consists of a state and a complete action profile. Two profiles leading to the same successor count as two entries. This is the transition count used in AHK §2.1. Write $q$ for the number of states. [Alur, Henzinger, and Kupferman (2002)](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=7)

## What Lean counts

`FiniteCGS.cpreStats` returns the Boolean answer and the number of transition queries made by the short-circuit search. Each query evaluates the transition function on one complete action profile. A reply landing outside the target rules out the proposed coalition move. The search succeeds as soon as it finds a proposal for which every reply reaches the target. The source code constructs each side's list of profiles once per search.

`cpreStats_spec` proves that the answer agrees with `cpreBool` and that the count is at most $D_s$. The length of each side's list is the product of the action counts of its members. Multiplying the two lengths gives $D_s$ for every coalition, including the empty and grand coalitions. The initial state of the matching-bits game has four entries. For the target of equal bits, the first player alone examines three entries and returns false. The grand coalition examines one and returns true. [Theorem](../../ATL/Model/FinitePredecessor.lean) · [Example](../../ATL/Examples/MatchingBits.lean)

## Budget per formula

Let $n_X$, $n_G$, and $n_U$ count occurrences of X, G, and strong U in the syntax tree. The following budget follows from the evaluator equations and the local counting theorem. The evaluator computes and tabulates compound operands before reusing their values. The caller supplies decisions for the atomic valuation.

| Constructor | Predecessor rounds for this occurrence | Maximum transition queries for this occurrence |
|---|---:|---:|
| Atom, negation, or disjunction | 0 | 0 |
| X | 1 | $m$ |
| G or U | $q$ | $qm$ |

Each round visits the states. A Boolean guard can skip a predecessor search. Summing over occurrences gives a total budget of $m(n_X+q(n_G+n_U))$ transition queries per evaluation. For example, take $q$ states, one action per agent, and an atom true at every state. For G applied to that atom, the evaluator runs all $q$ rounds even though the region is stable at initialization. Each round visits the unique profile at every state, giving $q^2$ queries with $m=q$.

The counter measures direct calls to the transition function. Total running time also depends on building the profile lists, accessing individual actions, deciding coalition membership and atomic labels, executing the transition function, and allocating Boolean tables. The Lean interface accepts a user-supplied transition function with its own evaluation cost. The local search bound is mechanized. The whole-formula budget above is derived from the implementation. [Evaluator](../../ATL/Model/FiniteCheck.lean)

## Indexed reachability worklist

For the reachability solver `Indexed.solve`, let $V$ be the number of vertex identifiers and $E$ the length of the input edge list. Both parallel edges and self-loops count with their input multiplicity. A **pop** removes the head of the worklist, including an entry skipped because its vertex was already seen or was ineligible. A **visit** processes one incoming edge occurrence during expansion. These units are specific to the indexed reachability algorithm.

The initial queue has $V$ entries. Each fresh expansion enqueues one predecessor for each incoming occurrence it visits. All enqueued entries are eventually popped. Thus the exact balance for a completed run is $\mathrm{pops}=V+\mathrm{visits}$. The expansion trace is duplicate-free, so an input occurrence can be visited only in the incoming list of its target and at most once. Lean proves $\mathrm{visits}\le E$ and $\mathrm{pops}\le V+E$, including empty graphs. [Worklist and proof](../../ATL/Game/IndexedWorklist.lean)

For the numbered move arena, the two edges contributed by each original table entry remain in the edge list even when the pair occurs elsewhere. Consequently $E=2m$ and $V\le 2m$. Lean proves at most $2m$ incoming visits and $4m$ pops for one reachability run on this arena. [Arena-specific bounds](../../ATL/Model/NumberedArena.lean)

For safety, `numberedSafe` runs the same solver once with the responder as the reachability player. An unsafe original state is a target, and a pending proposal is never a target. The complement of the resulting region at original states is the safety region of the coalition that made the proposals. The same bounds of $2m$ visits and $4m$ pops apply because `numberedReach_work` quantifies over both ownership and target labels. [Correctness and bounds](../../ATL/Model/NumberedArena.lean)

For strong until, `stopOutside` makes every state outside the guard absorbing and keeps the original target. A target therefore wins at time zero even when its guard fails. Least-fixed-point induction proves `stoppedReach_iff` for arbitrary target predicates. The stopped CGS retains every action profile, so `numberedUntil_work` bounds one indexed run by $2m$ visits and $4m$ pops in terms of the original table. Its successors depend on the guard, which must be accounted for when constructing the numbered arena. [Reduction and proof](../../ATL/Model/NumberedUntil.lean)

### Representation costs outside the worklist count

| Operation | Representation used by the current implementation |
|---|---|
| Enumerating vertices | Take the sources of the arena edge list and remove duplicates with list equality tests. |
| Encoding and decoding | Encoding searches for a node with `List.idxOf`. Decoding indexes a linked list by position. Pending-node equality may compare actions of coalition members. |
| Preparing adjacency and counters | Build outgoing and incoming vectors from the numbered edge list, then compute outdegrees and initialize the pending counts. |

A bound on worklist events does not assign unit cost to these operations, to vector updates, or to the caller's ownership and target tests. In particular, the reference vertex numbering uses linear list searches. End-to-end time for an ATL formula requires bounds for preprocessing, objective evaluation, and the operations of the chosen cost model.

## Relation to AHK Theorem 5.2

For an explicit table with $m$ transitions and a formula of length $\ell$, AHK prove that model checking admits an $O(m\ell)$-time implementation. Proposition 5.1 constructs a turn-based game for each relevant coalition, using intermediate states for its moves. The proof of Theorem 5.2 applies linear-time reachability and invariance algorithms to games of size $O(m)$. The verified round-based evaluator uses the fixed-point equations of Figure 3. Establishing the paper's time bound for a Lean implementation additionally requires a cost model for the representation and a proof of linear work for each objective. [AHK §5.1, Proposition 5.1 and Theorem 5.2](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=24)
