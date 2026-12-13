# Literature review and proof coverage

13 December 2026 · [Mission](MISSION.md) · [Scope](SCOPE.md) · [Theorem catalogue](THEOREM_CATALOGUE.md) · [Bibliography](BIBLIOGRAPHY.md) · [Architecture](ARCHITECTURE.md)

## Third inventory

The [bibliography](BIBLIOGRAPHY.md) has 27 entries. Selected passages were consulted in 20 works, six are leads and one checks a convention. The [software review](docs/mechanization-review.md) separately links the code snapshots inspected. The [audit](docs/audit-2026-12-13.md) remains the build and axiom baseline for the unchanged Lean files.

| Family | Definitions | Proved | Partial | Open | Total |
|---|---:|---:|---:|---:|---:|
| [Games and semantics](THEOREM_CATALOGUE.md#games-and-semantics) | 4 | 15 | 0 | 0 | 19 |
| [Fixed points, strategies and dualities](THEOREM_CATALOGUE.md#fixed-points-strategies-and-dualities) | 0 | 9 | 3 | 4 | 16 |
| [Equivalence and expressive power](THEOREM_CATALOGUE.md#equivalence-and-expressive-power) | 0 | 9 | 2 | 3 | 14 |
| [Deduction and model existence](THEOREM_CATALOGUE.md#deduction-and-model-existence) | 1 | 16 | 0 | 0 | 17 |
| [Models and alternative presentations](THEOREM_CATALOGUE.md#models-and-alternative-presentations) | 0 | 0 | 2 | 4 | 6 |
| [Model checking](THEOREM_CATALOGUE.md#model-checking) | 0 | 4 | 3 | 5 | 12 |
| [Satisfiability, validity and reductions](THEOREM_CATALOGUE.md#satisfiability-validity-and-reductions) | 0 | 9 | 6 | 12 | 27 |
| **Total** | 5 | 62 | 16 | 28 | 111 |

The catalogue links to 146 distinct Lean declarations. Of six additional entries, SEM-018 and SEM-019 index existing proofs that were missing from the previous table. FP-016, EQ-007, SAT-026 and SAT-027 record outstanding obligations. No new Lean theorem was added. These counts describe the inventory and cannot measure a percentage of the project completed.

## Findings from the third pass

- [Representation and model checking](docs/model-representations.md) compares the 1998 technical report with the 2002 journal version. Retain the explicit CGS baseline. The ATS translation needs coverage of states without incoming edges. The all-coalition Lean relation already avoids the fixed-coalition pitfall. Full collation with the FOCS 1997 proceedings remains pending.
- [Flat and single-variable formulas](docs/fragment-reductions.md) records the X-only hardness construction from GV14 and separates one-letter CTL hardness from translation of arbitrary ATL. Two paper constructions specify the corresponding obligations in the original grammar.
- [Previous mechanizations](docs/mechanization-review.md) distinguishes the two Coq publications, their shared archive reference and a separate unfinished repository. The archive was not available for version or build checks. The Lean library comparison identifies possible machine definitions and missing simulation proofs.
- [Finite checks](docs/review-checks.md) cover representation, strategy quantifiers, markers, two-round plans and five-step fixed points. They do not change formal proof status.

## Decisions carried forward

- Keep the original grammar. The release separation supports a possible short proof of strictness against alternation-free alternating μ-calculus (EXP-006).
- Preserve the [image-finite scope](docs/co-strategies.md) for the proposed finite-rank proof and distinguish profile replies from state selectors.
- Use the [two hardness routes](docs/reduction-sources.md) as the current baseline. Separate correctness, event counts, time on encoded inputs, fine implementation time and hardness. Compare alternative machine foundations before committing to one.
- Retain the one-fresh-player reduction for membership (SAT-016). Padding the hardness instances does not decide which empty-support inputs the tight problem admits.

## Next literature pass

1. Reconcile the remaining representation and validity results REP-001–003 with the scope of the completeness theorem. Check the original playability definitions, the correction for infinite domains and whether any existing Lean theorem needs narrower documentation.
2. Trace the fixed-signature automata and variable-signature elimination arguments independently. Compare the encoding and player dependence of the upper bounds with SAT-009, SAT-012–018 and the zero-player diagnostic. Distinguish the published ATS algorithms from the implemented CGS decision procedure.
3. Compare the two proposed complexity foundations at theorem level. Check the upstream P definition and whether a compact circuit can yield the required uniform formula writer. Revisit the FOCS text and the Coq archive if accessible. Do not equate any third-party mirror with the cited source without evidence.

The current phase is literature review. Development of additional Lean proofs and cost procedures is paused.
