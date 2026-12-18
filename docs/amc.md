# Classical ATL inside alternation-free AMC

[AHK02 §6.1 and Theorem 6.1](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=30) · [Catalogue](../THEOREM_CATALOGUE.md#equivalence-and-expressive-power) · [Checks](../PROGRESS.md#alternation-free-amc)

## Language and scope

[AMC](../ATL/Expressiveness/AMC.lean) uses the positive normal form of the alternating μ-calculus. Atomic labels have positive and negative forms. Variables occur positively. The box for A means the negation of the strategic next for A applied to the complement of the target. It does not exchange A for the other players.

Index 0 refers to the innermost binder. Entering a new binder shifts the old indices by one. The admissibility context remembers which variables are still available and their binder kinds. A μ step retains earlier μ variables and drops earlier ν variables. A ν step does the converse. An earlier variable that was dropped stays unavailable. The empty initial context rules out free indices. AFSentence.closed also derives this independently stated scoping property.

| Formula | Dependency test |
|---|---|
| μX.μY.X | Accepted. The intervening binder is of the same kind. |
| νX.μY.Y | Accepted. The inner variable has its own binder. |
| νX.μY.X | Rejected. The occurrence of X crosses μ. |
| νX.μY.νZ.X | Rejected. The inner ν cannot restore access to X. |

[AMCSemantics](../ATL/Expressiveness/AMCSemantics.lean) interprets μ by the intersection of prefixed sets and ν by the union of postfixed sets. Monotonicity gives both fixed-point equations. A sentence has the same interpretation in every environment. Duality for open formulas complements the environment, because negating a formula leaves its variable indices in place.

## Embedding

[Formula.toAMC](../ATL/Expressiveness/AMCTranslation.lean) maps a negation to the syntactic dual. It preserves atoms and disjunction, and uses the strategic diamond for next. Write T for the translation. The two temporal clauses are

$$
T(\langle\!\langle A\rangle\!\rangle Gp)
=\nu Z.\bigl(T(p)\land\langle A\rangle Z\bigr),
$$

$$
T(\langle\!\langle A\rangle\!\rangle (p\ U\ q))
=\mu Z.\bigl(T(q)\lor(T(p)\land\langle A\rangle Z)\bigr).
$$

Each operand translates under every admissibility context. The new variable occurs only under the diamond of its own binder. Formula.amc_embedding combines the fragment check, closure and equality with the state set defined by history-based ATL semantics. No finite branching assumption is used.

## Strictness on finite games

[AMCStrictness](../ATL/Expressiveness/AMCStrictness.lean) uses one fixed sentence

$$
\nu Z.\bigl((p_0\lor p_1)\land(p_1\lor\langle\{0\}\rangle Z)\bigr).
$$

The release theorem identifies its truth set with the region where player 0 can enforce that at least one label holds through the first occurrence of the second label, or forever if that label never occurs. The [finite release family](../ATL/Expressiveness/FiniteRelease.lean) provides two states on the same table with identical truth for the proposed ATL definition and different truth for this sentence. The table has exactly 4m+1 states for a candidate of m syntax nodes. The pair may depend on the candidate. The sentence is fixed throughout.

This proves strict inclusion for the original language on the two-player, two-atom signature. It gives no lower bound for minimal separating tables and makes no claim about ATL*.

Run `lake build` and `lake env lean checks/AMC.lean`. The [regression](../checks/AMC.lean) checks scope, dependency rejection, shadowing and the exact dualized translation of nested G and U.
