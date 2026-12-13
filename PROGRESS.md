# Literature review and proof coverage

13 December 2026 · [Mission](MISSION.md) · [Scope](SCOPE.md) · [Theorem catalogue](THEOREM_CATALOGUE.md) · [Bibliography](BIBLIOGRAPHY.md) · [Architecture](ARCHITECTURE.md)

## Fourth inventory

The [bibliography](BIBLIOGRAPHY.md) has 29 entries. Selected passages were consulted in 22 works, six are leads and one checks a convention. External code snapshots are listed separately in the [software inventory](docs/mechanization-review.md) and [machine comparison](docs/machine-reductions.md). The [audit](docs/audit-2026-12-13.md) remains the build and axiom baseline for the unchanged Lean sources.

| Family | Definitions | Proved | Partial | Open | Total |
|---|---:|---:|---:|---:|---:|
| [Games and semantics](THEOREM_CATALOGUE.md#games-and-semantics) | 4 | 15 | 0 | 0 | 19 |
| [Fixed points, strategies and dualities](THEOREM_CATALOGUE.md#fixed-points-strategies-and-dualities) | 0 | 9 | 3 | 4 | 16 |
| [Equivalence and expressive power](THEOREM_CATALOGUE.md#equivalence-and-expressive-power) | 0 | 9 | 2 | 3 | 14 |
| [Deduction and model existence](THEOREM_CATALOGUE.md#deduction-and-model-existence) | 1 | 16 | 0 | 0 | 17 |
| [Models and alternative presentations](THEOREM_CATALOGUE.md#models-and-alternative-presentations) | 0 | 0 | 2 | 6 | 8 |
| [Model checking](THEOREM_CATALOGUE.md#model-checking) | 0 | 4 | 3 | 6 | 13 |
| [Satisfiability, validity and reductions](THEOREM_CATALOGUE.md#satisfiability-validity-and-reductions) | 0 | 9 | 7 | 15 | 31 |
| **Total** | 5 | 62 | 17 | 34 | 118 |

The catalogue links to 147 distinct Lean declarations. Seven new entries isolate two representation obligations, one model-checking reduction and four satisfiability obligations. The 62 proved entries are unchanged. The inventory includes alternative proofs and tests of boundary cases. Its row counts do not measure a percentage of the project completed.

## Findings from the fourth pass

- [Effectivity](docs/effectivity.md) traces the original argument to Pauly's dissertation and the correction in GJT13. Exact representation on infinite outcome sets needs true playability. The abstract soundness argument uses empty-coalition invariants and finite completeness to compare validities. It leaves the existing Lean completeness statement unchanged.
- [Upper bounds](docs/satisfiability-upper-bounds.md) distinguishes the fixed-signature automata theorem from uniform type elimination. SAT-029 gives a paper bound on total matching calls for explicit coalition masks. SAT-009 still needs an encoded time proof.
- [Machine reductions](docs/machine-reductions.md) identifies a concrete theorem for the stack-to-tape P comparison and an external machine-to-circuit compiler. MC-013 and SAT-031 are candidate alternatives to the [alternating-machine routes](docs/reduction-sources.md). Their ATL reductions and costs remain unverified in Lean.
- [Finite checks](docs/fourth-review-checks.md) cover all two-state, two-player playable frames for the induction schemes and a restricted family of addressed circuits. A cyclic control distinguishes least circuit truth from mere local support.

## Decisions carried forward

- Keep the original grammar and [explicit CGS baseline](docs/model-representations.md). Maintain the distinctions between coalition matching, model coverage and satisfaction at a point.
- Preserve the [image-finite scope](docs/co-strategies.md) of the proposed natural-number rank proof. Exact representation and equality of validities require different hypotheses.
- Keep the [restricted fragment arguments](docs/fragment-reductions.md) separate from the main upper bounds. The single-variable hardness route does not require the full block translation.
- Continue to separate semantic correctness, event counts, cost on words and the fine O(mℓ) implementation target. The complexity libraries remain external candidates. No change of Lean toolchain or dependencies has been made.

## Next literature pass

1. Consolidate the four reviews into a dependency order for formal work. Identify the minimum set of statements needed for the original language, independent literature comparisons and optional alternative proofs. Keep alternative routes out of the count of mandatory milestones.
2. Recheck the highest-risk transfers before coding. Prioritize the exact semantics of abstract validity, the scope of the existing finite-table bridge and how invalid input and empty support are handled at the interface. Check that the proof plan for explicit model checking charges arena construction and formula evaluation.
3. Compare the external circuit path with a self-contained construction on the same machine interface, including transitive axioms, version compatibility and licensing. Access to the original FOCS text and the cited Coq archive remains unresolved. Neither item is evidence against the current CGS formalization.

The current phase is literature review. Development of additional Lean proofs and cost procedures is paused.
