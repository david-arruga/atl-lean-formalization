# Literature review and proof coverage

13 December 2026 · [Mission](MISSION.md) · [Scope](SCOPE.md) · [Theorem catalogue](THEOREM_CATALOGUE.md) · [Bibliography](BIBLIOGRAPHY.md) · [Architecture](ARCHITECTURE.md)

## First inventory

The first pass traces classical results from AHK02, GvD06, WLWW06 and LMO08 to earlier dependencies, corrections, comparisons and later fragments. The [bibliography](BIBLIOGRAPHY.md) contains 20 records, with selected passages reviewed in 13 works, six leads and one convention check. The [audit](docs/audit-2026-12-13.md) provides the build and axiom evidence for the unchanged Lean sources.

| Family | Definitions | Proved | Partial | Open | Total |
|---|---:|---:|---:|---:|---:|
| [Games and semantics](THEOREM_CATALOGUE.md#games-and-semantics) | 4 | 13 | 0 | 0 | 17 |
| [Fixed points, strategies and dualities](THEOREM_CATALOGUE.md#fixed-points-strategies-and-dualities) | 0 | 9 | 2 | 0 | 11 |
| [Equivalence and expressive power](THEOREM_CATALOGUE.md#equivalence-and-expressive-power) | 0 | 9 | 2 | 2 | 13 |
| [Deduction and model existence](THEOREM_CATALOGUE.md#deduction-and-model-existence) | 1 | 16 | 0 | 0 | 17 |
| [Models and alternative presentations](THEOREM_CATALOGUE.md#models-and-alternative-presentations) | 0 | 0 | 2 | 4 | 6 |
| [Model checking](THEOREM_CATALOGUE.md#model-checking) | 0 | 4 | 3 | 4 | 11 |
| [Satisfiability, validity and reductions](THEOREM_CATALOGUE.md#satisfiability-validity-and-reductions) | 0 | 9 | 5 | 10 | 24 |
| **Total** | 5 | 60 | 14 | 20 | 99 |

The catalogue links to 141 distinct Lean declarations. A proof of one local lemma and an entire complexity classification carry different amounts of work. Several rows track intermediate results used by other rows. The corpus is still expanding, so these counts cannot estimate the percentage of all ATL mathematics formalized.

## Decisions supported by the review

- Keep the original grammar. The release separation supports a possible short proof of strictness against alternation-free alternating μ-calculus (EXP-006).
- Record the domain of every equivalence. General co-strategy statements, exact representation of coalition powers and equality of validities require different proofs (FP-007–008, REP-001–003).
- Expose the four signature conventions and the one-fresh-player reduction. Check the empty-support case before stating a theorem for tight inputs (SAT-015–018).
- Keep model-checking correctness, fine time, decision-class membership and hardness as distinct targets (MC-001–011). The same distinction applies to elimination and the two satisfiability bounds (SAT-005–014).

## Next literature pass

1. Trace the source problems for MC-007, SAT-011 and SAT-018. I81 Prop. 6 sketches its hardness argument and EH85 Remark 5.2 points to another logic. Specify reductions and source encodings all the way to a proved complexity basis. Review the [dead-end test](ARCHITECTURE.md#modal-reduction) against any serial source alternative.
2. Extract the complete co-move and co-strategy definitions and the precise game assumptions in GvD06, GS09 and alternative game-theoretic semantics. Check whether positionality extends beyond the present finite-state theorem under the intended branching assumptions.
3. Review AHK97 alongside AHK02 and the later model translations. Trace the original and extended grammars through each hardness argument, the single-variable results and the fixed-coalition distinction in AHKV98.
4. Expand the bibliography of mechanizations and look for updated publications and corrections. Check the Coq code version against the claims in ZLS12 and LSZ14 before recording code-level coverage.

The current phase is literature review. Development of additional Lean proofs and cost procedures is paused.
