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

## Relation to AHK Theorem 5.2

For an explicit table with $m$ transitions and a formula of length $\ell$, AHK prove that model checking admits an $O(m\ell)$-time implementation. Proposition 5.1 constructs a turn-based game for each relevant coalition, using intermediate states for its moves. The proof of Theorem 5.2 applies linear-time reachability and invariance algorithms to games of size $O(m)$. The verified round-based evaluator uses the fixed-point equations of Figure 3. Establishing the paper's time bound for a Lean implementation additionally requires a cost model for the representation and a proof of linear work for each objective. [AHK §5.1, Proposition 5.1 and Theorem 5.2](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=24)
