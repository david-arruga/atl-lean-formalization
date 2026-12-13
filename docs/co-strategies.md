# Co-strategies, joint plays and branching

[Catalogue FP-006–015](../THEOREM_CATALOGUE.md#fixed-points-strategies-and-dualities) · [Sources](../BIBLIOGRAPHY.md) · [Project scope](../SCOPE.md)

**Status.** The library verifies the two selector presentations, joint evaluation, the dual fixed points and co-strategy semantics, positional equivalence on image-finite games and the infinite-branching test. The separate comparison with clocked semantic evaluation games remains open (FP-014).

## What a co-move returns

Let u be a legal move of coalition A at state s. Write Ext(s,u) for its legal complete profiles and Out(s,u) for their successor states under δ. Menus are nonempty. Use histories of states ending at s.

| Source | Value on u | Required property |
|---|---|---|
| [GvD06 Defs. 11–12](../BIBLIOGRAPHY.md#gvd06) | A state r(u) | r(u) belongs to Out(s,u). |
| [GS09 Defs. 2.26–2.32](../BIBLIOGRAPHY.md#gs09) | A profile c(u) | c(u) belongs to Ext(s,u). |

Given c, put r(u) = δ(s,c(u)). Given r, choose for each u a legal extension with successor r(u). Each fibre is nonempty by definition. Applying this conversion at each history preserves the entire successor function on proposals. In particular it preserves the image of the function, every independently compatible state path, and the play obtained against any given strategy. A positional selector can be lifted by making the choice once per state and proposal. Several extensions can yield the same selected state, so a round trip need not recover the original profile. Observations of actions would require a new comparison.

[CoStrategy](../ATL/Game/CoStrategy.lean) defines `CoMove` and `CompletionMove` with their legality proofs. Theorem `project_liftMove` proves that projection after lifting is the identity. The pointwise version `project_liftStrategy` uses all histories. Theorems `completionOutcome_iff` and `liftStrategy_outcome_iff` identify the two path predicates. See also `coStrategy_iff_completion` in [CoStrategyDuality](../ATL/Game/CoStrategyDuality.lean) for guarantees of an arbitrary path objective.

A co-strategy supplies a response function at each history. Its argument includes the current coalition proposal. An ordinary strategy of the complementary coalition observes only the state history. Also distinguish the logical negation of enforceability, which permits a separate bad path for each entire candidate strategy. Moving from that negation to one causal response rule for all proposals is the substance of the duality theorem.

## Which play is unique

Fix an initial state s, an A-strategy F and a state-valued co-strategy r. Recursively set q₀ = s and qᵢ₊₁ = r(hᵢ)(F(hᵢ)), with hᵢ the state prefix through qᵢ. Induction gives a unique joint play. Its next state belongs to both the successors compatible with F and the image of r. The reverse implication would require the *same proposal* to witness both facts.

**Two-bit test.** At either Boolean state use two players, one bit each, with successor x XOR y. Take A to be the first player. Let F choose x = 0 everywhere. Let c(x) = (x,0), so r(x) = x.

- With F alone, choosing y freely permits either successor.
- With r alone, varying the proposed x permits either successor.
- From state 0, the intersection of those separate outcome sets includes every binary path starting at 0. Joint evaluation gives only the constant zero path. In particular the path 0,1,1,… belongs to the intersection and fails the recursion at its first step.

[Joint evaluation](../ATL/Game/CoStrategy.lean) formalizes the recursive clause in GvD06 Definition 12. Theorem `jointPlay_iff` identifies the unique solution with `coPlay`, and `coPlay_outcomes` proves both separate memberships. Theorem `coOutcome_iff_exists_coPlay` realizes any co-outcome by **some** proposal strategy. Its construction uses history length to choose the prescribed proposal along that path. The [two-bit test](../ATL/Examples/MergedOutcomes.lean) proves that the proposal strategy cannot be fixed in advance in this last statement. The example distinguishes the recursion from an interpretation of joint consistency as intersection. It leaves the recursive clause intact.

## Temporal duals

Write C(Y) for the states where A has a proposal all of whose successors lie in Y. Put D(Y) = ¬C(¬Y), taking complements in the state space. By [the one-step response theorem](../ATL/Game/Coalition.lean), D(Y) means that each proposal admits a compatible successor in Y. Choice packages this family as one selector with image in Y, as proved by [dpre_iff](../ATL/Game/CoStrategy.lean).

Complementation reverses the order of regions and interchanges least and greatest fixed points. Apply it to [G](../ATL/Game/Always.lean) and [strong U](../ATL/Game/Until.lean).

| Failed objective | Region | Selector obligation |
|---|---|---|
| ⟨⟨A⟩⟩G P | μY. (¬P ∪ D(Y)) | Force eventual ¬P. On image-finite games a finite rank suffices. |
| ⟨⟨A⟩⟩(P U Q) | νY. (¬Q ∩ (¬P ∪ D(Y))) | Exclude Q and, while P holds, stay in the region. |

For the second row, a play either avoids Q forever or reaches ¬P while Q has been false up to and including that position. Each occurrence of Q then has a **strictly earlier** guard failure. At time zero a true Q already wins strong until regardless of P. After the failure the selector can be arbitrary.

### Proof on arbitrary game structures

[CoStrategyDuality](../ATL/Game/CoStrategyDuality.lean) proves the unfolding equation and the appropriate induction principle for each row. If Y is closed under the first operator, its complement is a safety invariant. If Y is post-fixed under the second, its complement is closed under the strong-until operator. These two inclusions prove extremality, even for infinite branching.

For a concrete co-strategy, use a game on the same states with two players. One selects a proposal m, the other a function r defined on all proposals. The next state is r(m). These two choices happen simultaneously. The equality of outcome predicates in `responseOutcome_iff` preserves the history without adding intermediate states. The controllable predecessor of the function player is exactly D by `response_cpre_iff`. This construction is semantic. No enumeration or efficiency bound for the set of response functions is needed.

For failed G, the response game's reachability region for ¬P is closed under the first operator. Leastness puts every failed safety state in that region. A winning reachability strategy then yields the required co-strategy. In particular this implication needs no finite rank. For failed U, the second operator supplies a release invariant in the same game. Its positional strategy supplies a positional response at every losing state. In both cases an alleged winning strategy in the original game contradicts the co-strategy along their joint play.

The library states the three clauses of [GS09 Theorem 2.33](https://arxiv.org/pdf/0803.2306#page=11) directly for formula satisfaction using complete profiles. Look for `not_satisfies_next_iff_completion`, `not_satisfies_always_iff_completion` and `not_satisfies_until_iff_completion`. The two positional versions of Remark 2.34 appear in [ImageFinitePositional](../ATL/Model/ImageFinitePositional.lean).

## How much finiteness is needed

[GvD06 Def. 1 and Remark 2](../BIBLIOGRAPHY.md#gvd06) allow infinitely many states with finitely many players and finite menus at each state. This implies [Game.ImageFinite](../ATL/Model/HennessyMilner.lean), which requires only a finite cover of successor states at each state. It allows even infinitely many actions leading to the same few states.

For an increasing chain Y₀ ⊆ Y₁ ⊆ ⋯, both C and D preserve its union on image-finite games. At a fixed state s, every successor in the union occurs at some finite index. Take the maximum of these indices over the finitely many such successors, using zero if there are none. At s, the resulting stage and the union agree on all successors, as used in [cpre_congr_successors](../ATL/Game/Basic.lean). Consequently the same proposal or replies work at that stage.

1. For positive U, start with Q and iterate Y ↦ Q ∪ (P ∩ C(Y)). The union is closed by the preceding argument. [reachUntil_induction](../ATL/Game/Until.lean) places all winners inside it. At a positive least index, choose a move into the preceding layer. Every compatible step decreases the index until Q, and P holds at each earlier position.
2. For negative G, start with ¬P and iterate Y ↦ ¬P ∪ D(Y). The same union argument and least-index choice give the required positional response. At a positive index choose one reply per proposal into the preceding layer.
3. For positive G and negative U the postfixed region gives an invariant directly. No finite bound is needed. X only requires a local witness. Induction on formulas then extends [the finite positional agreement theorem](../ATL/Model/Positional.lean) to image-finite games, with a separate choice for each strategic modality.

[ImageFinitePositional](../ATL/Model/ImageFinitePositional.lean) proves `predecessor_stage` with a single stage at a given state for **all** coalitions, followed by `reachUntil_iff_exists_layer` and `satisfiesPositional_eq_of_imageFinite`. For failed safety the response game inherits the original successor bound. The quantifiers in `not_safe_positional` select one policy, then a deadline for each losing starting state, then a possibly different violation time for each allowed path.

The natural-number rank can depend on the starting state. Even an infinite deterministic chain counting down from each natural number to zero has no common finite bound. For unrestricted branching the first-entry argument can instead use transfinite approximants and well-founded descent. Any such extension needs a stabilization proof and lies beyond the image-finite argument.

## A test beyond image-finite games

[GKR18 Defs. 2.1–2.3 and Thms. 4.29, 5.1, 5.6](../BIBLIOGRAPHY.md#gkr18) distinguish positional object-level strategies from strategies in semantic evaluation games. The source takes release as primitive and defines G. Compare on the shared grammar after justifying the abbreviation. The evaluation games and their clocks are a separate semantic presentation.

In GKR18 Example 3.11 an opponent at a non-p root chooses any natural number i. The next state is (i,0), then the second component increments deterministically. Exactly (i,i) on that branch satisfies p. Every path reaches p, so ⟨⟨∅⟩⟩F p holds under ordinary semantics. The first hit is at step i+1, defeating every uniform finite bound chosen at the root. Each immediate successor separately admits a finite bound. This distinguishes the finitely bounded reading even for a formula in the original language. GKR18 Prop. 5.7 derives failure of the finite model property for that reading.

[InfiniteBranching](../ATL/Examples/InfiniteBranching.lean) proves ordinary ATL truth at the root, a first hit at n+1 against any proposed bound n, exclusion from every finite layer and failure of image-finiteness. The model uses a singleton menu away from the root. These statements implement the path and finite-deadline comparison in Example 3.11. The evaluation games and the full result of Proposition 5.7 have not been formalized. The example is outside the finite CGS class and supplies no counterexample to the ordinary finite model theorem.
