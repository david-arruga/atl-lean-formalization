# Architecture notes from the literature review

These findings describe proof obligations for the [catalogue](THEOREM_CATALOGUE.md). The proposed constructions below are mathematical arguments awaiting formalization. The [December source audit](docs/audit-2026-12-13.md) records the current implementation.

## Modal reduction

**SAT-018.** In the proof of the arbitrary-agent lower bound, [WLWW06 Lemma 4.10](https://www.cs.ox.ac.uk/people/michael.wooldridge/pubs/jlc2006.pdf#page=21) translates a modal box into ⟨⟨∅⟩⟩X and expresses global truth via ⟨⟨∅⟩⟩G. This requires care when moving from Kripke structures to the total games used here. Standard [modal K](BIBLIOGRAPHY.md#sep) permits worlds without successors. Every pointed game here has a next state by [moveOutcome_nonempty](ATL/Game/Basic.lean).

**Test the unguarded translation.** Take global premise ⊤ and conclusion ◇⊤. A one-world frame with empty relation refutes global consequence in unrestricted K. In every total game, the proposed translation of ◇⊤ is ¬⟨⟨∅⟩⟩X ¬⊤, which holds at every state. Consequently the translated search for a countermodel is unsatisfiable. This rules out the unrestricted-source to total-target equivalence with this literal translation. It concerns a change of conventions. The published complexity classification remains the target.

**Candidate repair for the finite case.** Reserve a fresh proposition r marking real worlds. Translate atoms and Boolean operations homomorphically and put

$$
T(\Box\chi) = \langle\!\langle\emptyset\rangle\!\rangle X(r \to T(\chi)), \qquad
T(\Diamond\chi) = \neg\langle\!\langle\emptyset\rangle\!\rangle X\neg(r \land T(\chi)).
$$

For a global premise φ and a local counterexample to ψ, ask for satisfaction of

$$
r \land \langle\!\langle\emptyset\rangle\!\rangle G(r \to T(\varphi)) \land \neg T(\psi).
$$

- **Forward.** Mark every source world. Add one unmarked absorbing state and send each dead end there. Keep all existing edges. The resulting serial graph has a one-player CGS realization by choosing successors. Structural induction at marked states preserves the modal clauses, including vacuous box truth.
- **Backward.** Restrict to marked worlds reachable from the root by a path entirely in marked worlds. Keep edges between these worlds, allowing dead ends. Every marked successor of a retained world is retained. The same induction applies. The outer empty-coalition G supplies φ at each retained world while the root violates ψ.
- **Still required.** Prove the finite source hardness or a finite countermodel transfer for global K, prove the encoding and translation cost, and track complement polarity. Global consequence maps to unsatisfiability. A hardness proof for satisfiability can start from nonconsequence using closure of EXPTIME under complement. An alternative is a serial source problem with its own hardness proof.

The repository’s [CTL reduction](ATL/Satisfiability/CTLReduction.lean) assumes a finite serial source explicitly. It also names the grand coalition. Its proof covers a different interface and does not discharge SAT-018. Fresh r changes the propositional signature, so this repair alone would not prove the single-variable claim.

## Agent support and renaming

**SAT-015–018.** [GS09 Thm. 2.24](https://arxiv.org/pdf/0803.2306#page=9) gives the game construction behind [WLWW06 Lemma 3.2](https://www.cs.ox.ac.uk/people/michael.wooldridge/pubs/jlc2006.pdf#page=9). For any strict extension of the named players, replace all unnamed players by one whose menu at each state is the product of their menus. The coalition proposals for every occurrence in the formula are unchanged up to renaming. Completing a proposal ranges over exactly the same successors, because the joint outsider tuple can be packed or unpacked. In the reverse direction, one outsider takes the bundled role and all others have singleton menus.

An efficient proof interface would transport CPre for the coalitions actually occurring, followed by structural induction using the fixed-point results. Full alternating bisimulation on a common agent type demands more than this argument needs. The transformation of a witness game need not be run by the formula reduction. For supplied to tight satisfiability, name missing agents in a valid conjunct. Charge its size relative to the signature encoding. Distinguish an enumerated set from a binary count with exponentially many unnamed positions.

## Co-strategies and strategic duality

**FP-006–008.** In [GvD06 Lemma 18](BIBLIOGRAPHY.md#gvd06) and [GS09 Thm. 2.33](https://arxiv.org/pdf/0803.2306#page=11) a co-move picks a compatible completion for each proposed coalition move. A co-strategy makes these choices at successive histories. This object differs from both a single strategy of the complementary coalition and a response chosen after seeing a complete candidate strategy.

Let D(Y) be the complement of CPre(A, complement Y). The negative G target is the least fixed point of Y ↦ ¬P ∪ D(Y). The negative U target is the greatest fixed point of Y ↦ ¬Q ∩ (¬P ∪ D(Y)). Prove the selector and outcome correspondence on general games, using the existing [one-step response theorem](ATL/Game/Coalition.lean#L55). The [tree construction](ATL/Completeness/TreeModel.lean#L59) can observe move history in addresses. General state histories may merge profiles.

## Representation of coalition power

**REP-001–003.** For a state s, put Y in Eₛ(A) exactly when CPre(A,Y) holds at s. The sets in Eₛ(∅) are precisely the supersets of the set of actual successors. That set is a least member, giving a principal filter. This follows directly from [cpre_empty_iff](ATL/Game/Basic.lean). A general abstract playable effectivity function on an infinite outcome set may lack such a member.

Use [GJT13 Props. 4–6 and Thm. 1](BIBLIOGRAPHY.md#gjt13) when reading the older representation claim in [GJ04 Thm. 5](BIBLIOGRAPHY.md#gj04). Exact representation requires true playability in general. Ordinary playability suffices on finite outcome domains. Equality of ATL validities is a distinct statement for which GJT13 Remark 2 suggests a soundness and completeness argument. The number of players alone cannot settle this distinction.

## A shorter strictness argument to investigate

**EXP-005–006.** [AHK02 Thm. 6.1](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=31) includes the strict comparison between original ATL and alternation-free alternating μ-calculus. The embedding uses ν for G and μ for U. For strictness, the existing release separation suggests a direct witness using one greatest fixed point

$$
\nu Z.\bigl(Q \land (P \lor \langle\!\langle A\rangle\!\rangle X Z)\bigr).
$$

Choose the two label predicates of [FiniteWins](ATL/Expressiveness/FiniteRelease.lean). Its [unfolding and coinduction](ATL/Game/Release.lean#L75) characterize that greatest fixed point. [LMO08 Thm. 4.3](BIBLIOGRAPHY.md#lmo08) and the finite Lean witness then exclude every equivalent original formula. This route needs the target calculus, binding, positivity, alternation-freedom and its semantics. The full ATL* comparison need not enter the proof.

## Encoding and execution

**MC-004–011.** The sequential search issue and missing all-states evaluator are documented in the [source audit](docs/audit-2026-12-13.md#findings). A separate dependency is [I81 Prop. 6](BIBLIOGRAPHY.md#i81). In AGAP the target wins immediately. A different sink loses even when marked AND. For an ATL reduction, label the target and use self-loops at sinks so that no new way to reach the target is introduced. Use two players with the protagonist controlling OR and the opponent controlling AND. Prove agreement by acyclic induction and verify log-space output, including menu counts and the fixed formula. The source gives a proof sketch of hardness.

**SAT-009–014.** The exponential upper-bound branch is type elimination. Its shared witness tables and counts are relevant to the cost proof. The certificate-producing search is a separate correctness witness. For fixed signatures, a one-player CTL reduction can be lifted by interpreting E with the full, known agent set and A with the empty coalition. Verify the inverse graph semantics for all target games and use dummy moves only in the forward witness. [EH85 Thm. 4.1 and Remark 5.2](BIBLIOGRAPHY.md#eh85) give the finite model bridge and point to a lower-bound argument that still needs reconstruction for the source grammar.
