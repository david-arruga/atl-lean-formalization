# Co-strategies, joint plays and branching

[Catalogue FP-006–015](../THEOREM_CATALOGUE.md#fixed-points-strategies-and-dualities) · [Sources](../BIBLIOGRAPHY.md) · [Project scope](../SCOPE.md)

**Status.** This is a comparison of definitions and a proof plan. The linked Lean theorems concern particular components. The selector conversion, co-strategy semantics, example with a co-strategy and extension of the positional theorem below remain paper arguments.

## What a co-move returns

Let u be a legal move of coalition A at state s. Write Ext(s,u) for its legal complete profiles and Out(s,u) for their successor states under δ. Menus are nonempty. Use histories of states ending at s.

| Source | Value on u | Required property |
|---|---|---|
| [GvD06 Defs. 11–12](../BIBLIOGRAPHY.md#gvd06) | A state r(u) | r(u) belongs to Out(s,u). |
| [GS09 Defs. 2.26–2.32](../BIBLIOGRAPHY.md#gs09) | A profile c(u) | c(u) belongs to Ext(s,u). |

Given c, put r(u) = δ(s,c(u)). Given r, choose for each u a legal extension with successor r(u). Each fibre is nonempty by definition. Applying this conversion at each history preserves the entire successor function on proposals. In particular it preserves the image of the function, every independently compatible state path, and the play obtained against any given strategy. A positional selector can be lifted by making the choice once per state and proposal. Several extensions can yield the same selected state, so a round trip need not recover the original profile. Observations of actions would require a new comparison.

A co-strategy supplies a response function at each history. Its argument includes the current coalition proposal. An ordinary strategy of the complementary coalition observes only the state history. Also distinguish the logical negation of enforceability, which permits a separate bad path for each entire candidate strategy. Moving from that negation to one causal response rule for all proposals is the substance of the duality theorem.

## Which play is unique

Fix an initial state s, an A-strategy F and a state-valued co-strategy r. Recursively set q₀ = s and qᵢ₊₁ = r(hᵢ)(F(hᵢ)), with hᵢ the state prefix through qᵢ. Induction gives a unique joint play. Its next state belongs to both the successors compatible with F and the image of r. The reverse implication would require the *same proposal* to witness both facts.

**Two-bit test.** At either Boolean state use two players, one bit each, with successor x XOR y. Take A to be the first player. Let F choose x = 0 everywhere. Let c(x) = (x,0), so r(x) = x.

- With F alone, choosing y freely permits either successor.
- With r alone, varying the proposed x permits either successor.
- From state 0, the intersection of those separate outcome sets includes every binary path starting at 0. Joint evaluation gives only the constant zero path. In particular the path 0,1,1,… belongs to the intersection and fails the recursion at its first step.

Use the recursion when formalizing the combination in GvD06 Def. 12. The existing [merged-outcome example](../ATL/Examples/MergedOutcomes.lean) treats two ordinary strategies on this transition table. [profile_outcome_unique](../ATL/Game/StrategyProfile.lean) already asks for outcomes of a combined strategy. Neither result defines a co-strategy.

## Temporal duals

Write C(Y) for the states where A has a proposal all of whose successors lie in Y. Put D(Y) = ¬C(¬Y), taking complements in the state space. By [the one-step response theorem](../ATL/Game/Coalition.lean), D(Y) means that each proposal admits a compatible successor in Y. Choice packages this family as one selector with image in Y.

Complementation reverses the order of regions and interchanges least and greatest fixed points. Apply it to [G](../ATL/Game/Always.lean) and [strong U](../ATL/Game/Until.lean).

| Failed objective | Region | Selector obligation |
|---|---|---|
| ⟨⟨A⟩⟩G P | μY. (¬P ∪ D(Y)) | While P holds, decrease a well-founded rank until ¬P. |
| ⟨⟨A⟩⟩(P U Q) | νY. (¬Q ∩ (¬P ∪ D(Y))) | Exclude Q and, while P holds, stay in the region. |

For the second row, a play either avoids Q forever or reaches ¬P while Q has been false up to and including that position. Each occurrence of Q then has a **strictly earlier** guard failure. At time zero a true Q already wins strong until regardless of P. After the failure the selector can be arbitrary.

In each row, a selector keeping every compatible path bad refutes any winning strategy by taking the joint play. Conversely, extract choices from the displayed region and prove the path property for *every* proposal sequence. The [tree-model policy](../ATL/Completeness/TreeModel.lean) supplies a related construction on addresses. Its use of move histories needs separate justification before transfer to state histories.

## How much finiteness is needed

[GvD06 Def. 1 and Remark 2](../BIBLIOGRAPHY.md#gvd06) allow infinitely many states with finitely many players and finite menus at each state. This implies [Game.ImageFinite](../ATL/Model/HennessyMilner.lean), which requires only a finite cover of successor states at each state. It allows even infinitely many actions leading to the same few states.

For an increasing chain Y₀ ⊆ Y₁ ⊆ ⋯, both C and D preserve its union on image-finite games. At a fixed state s, every successor in the union occurs at some finite index. Take the maximum of these indices over the finitely many such successors, using zero if there are none. At s, the resulting stage and the union agree on all successors, as used in [cpre_congr_successors](../ATL/Game/Basic.lean). Consequently the same proposal or replies work at that stage.

1. For positive U, start with Q and iterate Y ↦ Q ∪ (P ∩ C(Y)). The union is closed by the preceding argument. [reachUntil_induction](../ATL/Game/Until.lean) places all winners inside it. At a positive least index, choose a move into the preceding layer. Every compatible step decreases the index until Q, and P holds at each earlier position.
2. For negative G, start with ¬P and iterate Y ↦ ¬P ∪ D(Y). The same union argument and least-index choice give the required positional response. At a positive index choose one reply per proposal into the preceding layer.
3. For positive G and negative U the postfixed region gives an invariant directly. No finite bound is needed. X only requires a local witness. Induction on formulas can then extend [the finite positional agreement theorem](../ATL/Model/Positional.lean) to image-finite games, with a separate choice for each strategic modality.

The natural-number rank can depend on the starting state. Even an infinite deterministic chain counting down from each natural number to zero has no common finite bound. For unrestricted branching the first-entry argument can instead use transfinite approximants and well-founded descent. Any such extension needs a stabilization proof and lies beyond the image-finite argument.

## A test beyond image-finite games

[GKR18 Defs. 2.1–2.3 and Thms. 4.29, 5.1, 5.6](../BIBLIOGRAPHY.md#gkr18) distinguish positional object-level strategies from strategies in semantic evaluation games. The source takes release as primitive and defines G. Compare on the shared grammar after justifying the abbreviation. The evaluation games and their clocks are a separate semantic presentation.

In GKR18 Example 3.11 an opponent at a non-p root chooses any natural number i. The next state is (i,0), then the second component increments deterministically. Exactly (i,i) on that branch satisfies p. Every path reaches p, so ⟨⟨∅⟩⟩F p holds under ordinary semantics. The first hit is at step i+1, defeating every uniform finite bound chosen at the root. Each immediate successor separately admits a finite bound. This distinguishes the finitely bounded reading even for a formula in the original language. GKR18 Prop. 5.7 derives failure of the finite model property for that reading.

Keep this test outside the finite CGS class. It concerns a change in timing semantics. It supplies no counterexample to ordinary positional truth or the repository’s finite model theorem.
