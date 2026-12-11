# Classical ATL in Lean

Use this index to find a theorem, inspect its assumptions, or identify an open obligation. The reference language is classical ATL on synchronous concurrent games with perfect information. A coalition chooses a pure strategy on histories of states. Each strategic modality introduces its own strategy. The finite input model is an explicit table of joint moves. ATL* and imperfect-information semantics are outside the current scope.

## Foundations

| Mathematical statement | Domain and convention | Lean definition or theorem | Source or relation |
|---|---|---|---|
| A joint move determines one successor. A coalition move constrains the components chosen by its members. | In a finite CGS every state–player pair has a nonempty action menu. The generic game type also admits infinite state spaces. | [FiniteCGS, toModel](../ATL/Model/FiniteCGS.lean) · [Compatible, moveOutcome, cpre](../ATL/Game/Basic.lean) | AHK §2.1 |
| Formulas are built from atoms, negation, disjunction, X, G and strong U. | At a state, U requires a finite target time on each outcome. The guard holds strictly before that time. The witness may depend on the outcome. | [Formula](../ATL/Formula.lean) · [Satisfies, satisfies_eventually_iff](../ATL/Semantics.lean) | AHK §§3.1–3.2 |
| Conjunction, implication, equivalence and eventually have their classical truth conditions. | Truth and falsity are abbreviations using a designated atom. F includes time zero. | [Definitions](../ATL/Formula.lean) · [Semantic laws](../ATL/Semantics.lean) | Derived from the chosen grammar |
| Quantifying over all compatible outcomes gives the same guarantee as quantifying over opponent strategies. | A fixed coalition strategy and a root. Strategies observe histories of states. Restriction to legal histories preserves guarantees. | [outcome_iff_exists_profilePlay](../ATL/Game/StrategyProfile.lean) · [enforces_iff_legalStrategy](../ATL/Game/LegalHistory.lean) | Correspondence with AHK §3.2 |
| Strategic X is the controllable predecessor. G is a greatest fixed point and strong U a least fixed point. | Predicates on states. Finite stabilization in at most q rounds uses a state space of size q. | [strategic_next_iff_cpre](../ATL/Game/Next.lean) · [safe_of_invariant](../ATL/Game/Always.lean) · [reachUntil_induction](../ATL/Game/Until.lean) · [finite U layers](../ATL/Model/FiniteUntil.lean) | AHK Fig. 3 and §6.1 |
| Positional and perfect-recall satisfaction agree for every formula. | Finite states, perfect information, arbitrary nesting of the classical modalities. | [satisfiesPositional_eq](../ATL/Model/Positional.lean) | AHK §3, positional strategies |
| Enlarging a coalition preserves guarantees. Disjoint coalitions can combine guarantees. | Arbitrary objectives on paths. In concurrent games a response chosen for each strategy can differ from one uniform response. | [enforces_coalition_mono](../ATL/Semantics.lean) · [enforces_superadditive](../ATL/Game/StrategyUnion.lean) · [response_order_gap](../ATL/Examples/MatchingBits.lean) | Coalition laws and AHK's simultaneous-choice example |

## Deduction and models

| Mathematical statement | Hypotheses and scope | Lean theorem | Source |
|---|---|---|---|
| Every theorem of the Hilbert calculus holds at every state. | Derivations without premises, with a designated atom for Boolean constants. Soundness also holds on the generic model. | [Derivable](../ATL/Deduction/Calculus.lean) · [Derivable.sound_model](../ATL/Deduction/Soundness.lean) | GvD Def. 27 and Props. 28–29 |
| Every consistent formula has a tree model. Uniform branching can be bounded using the agent count and formula size. | Finite player signature and designated atom. Bounding the branching degree allows trees of infinite depth. | [tree_model_exists](../ATL/Completeness/Truth.lean) · [bounded_branching_model](../ATL/Completeness/Branching.lean) | GvD Thm. 44 and Cor. 45 |
| A satisfiable formula has a finite table model. Finite validity is equivalent to derivability. | Enumerated finite signatures, at least one player and a designated atom. Completeness here concerns individual formulas. | [finiteSatisfiable_of_satisfies, finiteValid_iff_derivable, finite_countermodel_of_not_derivable](../ATL/Completeness/FiniteModel.lean) | GvD Thm. 46 and finite completeness |

## Equivalence and expressive power

| Mathematical statement | Hypotheses and scope | Lean theorem | Source or relation |
|---|---|---|---|
| Alternating bisimulation preserves every ATL formula. Logical equivalence implies bisimilarity under finite branching by distinct successor states. | Both models share agents and atoms. The converse requires image finiteness on both sides. | [satisfies_iff](../ATL/Model/Bisimulation.lean) · [logicallyEquivalent_iff_bisimilar](../ATL/Model/HennessyMilner.lean) | Alternating bisimulation and Hennessy–Milner characterization |
| CTL embeds into ATL. The reverse translation works for a single player. A proper coalition can distinguish two games that CTL cannot distinguish. | CTL quantifies over paths of the underlying transition relation. The separation uses two players. | [satisfies_toATL](../ATL/CTL/Embedding.lean) · [ofOnePlayerATL_satisfies, no_ctl_definition](../ATL/CTL/Expressiveness.lean) | AHK §3, comparison with branching-time logic |
| There is an instance of strategic release and an instance of dual strong until with no equivalent classical ATL formula. | Finite concurrent games, two agents and two atoms suffice. The game used to separate a proposed formula can depend on that formula. | [finiteCGS_release_not_definable, finiteCGS_dualUntil_not_definable](../ATL/Expressiveness/FiniteRelease.lean) | LMO Thm. 4.3 and dual consequence |

## Decision problems

| Question | Verified result | Open obligation |
|---|---|---|
| Given a finite table, a state and a formula, does the formula hold? | [check_correct](../ATL/Model/FiniteCheck.lean) covers the entire grammar, given decisions for atomic labels and membership in the formula's coalitions. | Correctness of this evaluator is established. The optimal running-time claim below is separate. |
| How much work does model checking take? | One numbered reachability, safety or guarded-until run uses at most 2m incoming visits and 4m queue pops for m original transition entries. [Arena bounds](../ATL/Model/NumberedArena.lean) · [guarded U](../ATL/Model/NumberedUntil.lean) | AHK Thm. 5.2. Prove an end-to-end bound for formula evaluation, including arena construction, numbering, representation costs and reuse of computed regions. [Cost analysis](semantica/coste-evaluador.md) |
| Given only a formula, does any finite model satisfy it? | For a nonempty finite player signature and a designated atom, [solve and check_correct](../ATL/Satisfiability/Decision.lean) decide finite satisfiability with an explicit model or a Hilbert refutation. [Model search](../ATL/Satisfiability/Search.lean) and [certificate search](../ATL/Satisfiability/CertificateSearch.lean) cover every finite witness of their respective kinds. The [finite model property](../ATL/Completeness/FiniteModel.lean) relates this question to satisfaction in the generic models. | The [CTL reduction](../ATL/Satisfiability/CTLReduction.lean) preserves finite satisfiability and the one-player payload size. The [type-elimination closure](../ATL/Satisfiability/TypeClosure.lean) satisfies Definition 4.1 and has linear cardinality. [Local type enumeration](../ATL/Satisfiability/LocalType.lean) realizes Definition 4.2 with at most 2^(4n) entries for n syntax nodes. [Signed next obligations](../ATL/Satisfiability/SuccessorType.lean) test compatibility with a given successor table. [Voting profiles](../ATL/Satisfiability/Voting.lean) implement the partial refutation function and specify M1–M2 for a supplied slot table. [Successor search](../ATL/Satisfiability/MatchingSearch.lean) derives that table from the closure and decides the existence of a matching child for each profile over a supplied family of candidates. [One-step realization](../ATL/Satisfiability/OneStepGame.lean) proves CGS compatibility when every legal profile selects a candidate type. The EXPTIME upper bound and the complexity-theoretic lower bound remain open. See [input size and agent-signature conventions](satisfiability-complexity.md). [Decision procedure in the literature](https://lics.siglog.org/2003/vanDrimmelen-SatisfiabilityinAlt.html) |

## References and verification

- AHK. Alur, Henzinger and Kupferman, *Alternating-Time Temporal Logic*, JACM (2002). [Paper](https://www.cis.upenn.edu/~alur/Jacm02.pdf)
- GvD. Goranko and van Drimmelen, *Complete axiomatization and decidability of Alternating-time temporal logic*, TCS (2006). Numbered results follow the version used in the repository's [deduction notes](semantica/leyes-de-coaliciones.md). [Published paper](https://doi.org/10.1016/j.tcs.2005.07.043)
- LMO. Laroussinie, Markey and Oreiby, *On the Expressiveness and Complexity of ATL*, LMCS (2008). [Paper](https://arxiv.org/abs/0804.2435)

The [README](../README.md) includes the verification commands and a more detailed module catalogue. The [axiom audit](../Audit.lean) lists declarations whose dependencies can be inspected. This index records selected mathematical commitments and their assumptions. Additional theorems can be added as their scope and sources are reviewed.
