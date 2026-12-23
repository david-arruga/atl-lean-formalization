# Fifth literature review · Where classical ATL coverage stops

18 December 2026 · [Mission](../MISSION.md) · [Conventions](../SCOPE.md) · [Catalogue](../THEOREM_CATALOGUE.md) · [Core checkpoint](../ROADMAP.md#core-checkpoint)

This is a proposed work programme following block 1165. The checkpoint records 65 proved claims and five definitions in the core. The 16 proved entries outside it retain their status. This review changes no theorem status and certifies no implementation cost.

**Follow-up through block 1189.** The inventory below is the original baseline. EQ-007, EXP-005–007, REP-001–003, REP-007–008 and SAT-028 are now proved. EQ-006 and REP-004 are partial. See the [current inventory](../ROADMAP.md#core-checkpoint).

## Admission and stopping rule

For each addition, name the classical ATL statement that would be weaker or ambiguous without it. Admit a result if it supplies a missing implication, identifies a necessary hypothesis with a separating example, or makes a semantic witness or complexity claim independently checkable. Give the exact signature, model class, syntax and input convention. Check for an existing theorem before adding an ID.

Stop at the first adequate interface with another theory. For example, a separating pair of games and the invariance argument can settle a question of expressibility. A decision procedure for the stronger logic would need a separate reason. A second proof of an established bound earns priority only if it resolves a specific dependence or changes the scope.

## Inventory of the 32 unresolved catalogue entries

The groups describe priority, independently of Open or Partial status. Each ID appears once in this table.

| Priority | Question | Entries |
|---|---|---|
| Classical theory | Which coalitions must a simulation match? | EQ-007, EQ-006 |
| Classical theory | Which predecessor functions come from games, and when can the domain be restricted? | REP-001, REP-002, REP-007, REP-008 |
| Classical theory | Which validities and strategic moves survive a change of representation? | REP-003, REP-004 |
| Classical theory | Where does original ATL stop expressing temporal objectives? | EXP-005, EXP-006, EXP-007 |
| Classical theory | How much branching can one formula force? | SAT-028 |
| Conditional comparison | Does a different evaluation game or frame convention change truth? | FP-014, REP-005, REP-006 |
| Conditional comparison | What changes under different encodings of moves? | MC-009, MC-010, MC-011 |
| Conditional comparison | Would tableaux or tree automata discharge an outstanding obligation? | SAT-012, SAT-019, SAT-020, SAT-030 |
| Conditional comparison | Does restricting syntax or improving a counting bound affect a stated result? | SAT-021, SAT-022, SAT-023, SAT-025, SAT-026, SAT-029 |
| Reserve | Would another hardness route close a gap in an existing reduction? | MC-012, MC-013, SAT-027, SAT-031 |

Start with the 12 classical theory entries. For mixed statements, separate semantic preservation from translation costs. A semantic proof alone leaves the full row unresolved. Activate one of the 16 conditional comparisons only for a named question left open by the first group or by the complexity checks below. Keep the four reserve routes available if a reduction needs repair. Record the reason for any deferral in the scope decision.

## Source comparisons and proof order

1. **Coalitions.** Compare the [two five-state systems](model-representations.md#which-coalitions-must-be-matched) directly with the printed clauses of [AHKV98, Theorem 9 and its definitions](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf#page=16). Check both directions for a fixed coalition and test the complementary next formula separately. Verify the printed symbols before attributing a discrepancy to the paper. The [CGS relation](../ATL/Model/Bisimulation.lean) quantifies over every coalition.
2. **Representation.** Track agents, available actions, outcome sets and valuations through each construction. Compare [LMO08, Theorems 3.1, 3.7, 3.12 and 4.2](https://arxiv.org/pdf/0804.2435) using the paper's encodings. Require explicit evidence for any complexity transfer. Keep the infinite-outcome obstruction to representation separate from the finite case.
3. **Expressiveness.** Use [LMO08, Theorem 4.3](https://arxiv.org/pdf/0804.2435) to check which grammar is at issue for release. Compare the ATS arguments in [WLWW06, Theorem 3.1 and Lemma 3.2](https://www.cs.ox.ac.uk/people/michael.wooldridge/pubs/jlc2006.pdf) with our CGS hypotheses. Prove the required transfer or give a direct CGS proof. State the two directions of any strict expressiveness comparison separately.
4. **Size.** Pair the forced-branching example with a bound on the model constructed from a successful satisfiability test. Distinguish immediate successors, total states, actions and the bit length of a transition table. Bounds on different quantities cannot establish tightness.

## Three candidates to check for reuse before registration

### Quotients of finite games

[Cerrito and David, Minimisation of ATL* Models, Theorems 2–3](https://www.ibisc.univ-evry.fr/~serena/MiniDraft.pdf) motivate a classical ATL specialization. EQ-001 supplies preservation and EQ-002 already relates logical equivalence and bisimilarity under finite branching. The additional obligation is to construct a game on blocks.

For a label-homogeneous stable partition, select a representative per block, inherit its legal moves and project successors to blocks. Prove that the projection graph matches moves in both directions for every coalition. Derive truth preservation and independence of representative at the level of formulas. Test equal labels with different strategic powers and equivalent states with different action names. Stop before a fastest refinement algorithm or a claim about the smallest model satisfying one formula.

**Checked at block 1838.** [StablePartition.projection](../ATL/Model/Quotient.lean) constructs the quotient and proves alternating bisimulation with the original model. Formula truth is independent of the original state and representative. State-dependent action types may differ inside a block; the [check](../checks/Quotient.lean) exercises that case. The existing fixed-coalition counterexample prevents replacing stability by label equality. No minimisation algorithm or smallest-model claim is made.

### Size of the scheduled witness

In [ScheduledModel](../ATL/Satisfiability/ScheduledModel.lean), let R count surviving labels and E count agenda entries. The carrier has R × max(1,E) × max(1,R) states. For an accepted input with R positive, the target is max(1,E) × R². If the chosen length L satisfies L ≥ 1, R ≤ 2^(4L) and E ≤ 4L, derive the bound 4L × 2^(8L). Prove those premises for the same input convention and transport the bound to a satisfying model. Check the empty agenda. This is a proposed consequence of the construction. It neither bounds the full encoding by the state count nor gives an optimality claim.

**Checked at block 1839.** [ScheduledModel.stateCount_bound](../ATL/Satisfiability/ScheduledSize.lean) derives `4L · 2^(8L)` for the decoded node count, and [satisfying_witness_bound](../ATL/Satisfiability/ScheduledSize.lean) supplies the satisfying state in that carrier. The proof reuses the closure and type bounds and exposes elimination's sublist bound. The [atom check](../checks/ScheduledSize.lean) covers an accepted empty agenda. This is a carrier count only.

### Limits of completeness for sets of premises

Use one player and one atom p. Take the empty coalition's eventual p together with the formulas obtained by applying its next operator n times to ¬p for every natural n, including zero. For any finite subset, put the first p strictly after all selected depths on a finite deterministic chain ending in a self-loop. For the whole set, use outcome existence and show that every depth on that outcome satisfies ¬p. This would separate finite satisfiability of every finite subset from joint satisfiability, clarifying the scope of DED-016. Stop at this example unless a public theorem requires a stronger consequence relation.

**Checked at block 1837.** [Noncompactness.noncompact](../ATL/Deduction/Noncompactness.lean#L122) quantifies over finite subsets by enumeration and excludes a joint model even on arbitrary state spaces. Each finite conjunction is also [consistent](../ATL/Deduction/Noncompactness.lean#L135) in the existing premise-free calculus. If the delays are exactly 0 through d−1 and the eventuality is included, [sharp](../ATL/Deduction/NoncompactnessSize.lean#L60) gives minimum size d+1, including d = 0. This settles the example without extending the consequence relation.

## Evidence needed for the central claims

Use [AHK02, §3.2 and Theorem 5.2](https://www.cis.upenn.edu/~alur/Jacm02.pdf) as a reference for the strategic semantics and the explicit model-checking bound. The following are acceptance questions for the next stage. Check existing evidence first.

| Challenge | Evidence to locate or supply | Limit |
|---|---|---|
| What exactly is EXPTIME here? | Trace the binary language, total decider, time quantifiers, hardness source and reduction cost. Relate the [machine choice](machine-choice.md) to one independently specified standard model in each direction the claims require. | Polynomial overhead can transfer class membership. Preserve any logspace reduction requirement separately. |
| Can a single instruction hide unbounded work? | List the primitives used, word widths, address bounds and allocation or initialization costs. Refine composite steps with constant or amortized constant cost where the linear bound needs it. | A polynomial simulation alone cannot certify the indexed linear bound. |
| Where does timing start? | Show the input supplied to [indexed evaluation](ahk52.md). Account separately for parsing, validation, building indices, labels, coalition data, scratch space and readout. Compose only compatible costs. | Keep the [binary decision result](explicit-completeness.md) separate unless the full preparation bound is proved. |
| Does the computed answer have the advertised meaning? | Trace both procedures to the same history-based semantics. For a positive strategic claim, consider checking legal positional choices, closure for always and decreasing ranks until the goal for until. | Reuse FP-004. A failed coalition claim alone does not supply a uniform opposing strategy. |

Proceed to audit when each priority question has a checked answer or an explicit narrowing of the public claim, each central claim has a traceable evidence chain, and each deferred item has a reason. A missing implication needed for a retained headline blocks that headline. Optional comparisons do not block unrelated results.

The search also considered normal forms, interpolation, strategy extraction and small models. This pass identified no additional interpolation result with a verified match to the selected language. Reopen coverage for a concrete missing classical theorem or correction. Full ATL*, imperfect information, probabilistic extensions, strategy logic, general synthesis and a general-purpose complexity library remain outside this programme.
