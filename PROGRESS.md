# Literature review and proof coverage

13 December 2026 · [Mission](MISSION.md) · [Scope](SCOPE.md) · [Theorem catalogue](THEOREM_CATALOGUE.md) · [Bibliography](BIBLIOGRAPHY.md) · [Architecture](ARCHITECTURE.md)

## Consolidated inventory

The [roadmap](ROADMAP.md) assigns all 118 entries to proof groups. The reference targets include 49 proved entries, five definitions, nine partial results and seven open results. The [full breakdown](ROADMAP.md#how-to-read-the-inventory) separates proof routes, independent comparisons and counterexamples. Four interface groups record additional work outside the catalogue. The synthesis changes no Lean proof status.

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

The catalogue links to 147 distinct Lean declarations. The fourth review added seven entries to isolate two representation obligations, one model-checking reduction and four satisfiability obligations. The 62 proved entries are unchanged. The inventory includes alternative proofs and tests of boundary cases. Its row counts do not measure a percentage of the project completed.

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

## Decisions after the four reviews

- The [agreement contract](docs/implementation-contracts.md) specializes the generic semantics to positive signatures and records the zero-player exception. The proposed word languages separate invalid input from semantic rejection. Empty support has different consequences for tight and general satisfiability.
- The [model-checking plan](docs/model-checking-plan.md) charges table preparation, proposal numbering, arena construction, worklists and complete formula evaluation. An indexed operation bound and polynomial membership on binary words need separate proofs.
- The [machine comparison](docs/machine-choice.md) selects a direct local computation argument for both hardness results. The circuit and alternating-graph approaches remain documented. The external source scan does not establish transitive axiom dependencies. No external code has been incorporated.
- [Reproducible tests](docs/synthesis-checks.md) compare projected ranks, address updates, cell assertions and bounded tape computations. The [README](README.md) is now in English.

## Next Lean checkpoint

On the next manual instruction, begin [agreement](ROADMAP.md#first-lean-checkpoint). Keep the signature boundary test and verify through the public import. Follow with support transport and the strategic duals. Resume cost proofs under the [dependency map](ROADMAP.md#dependency-map).

Access to the original FOCS text and the cited Coq archive remains unresolved. The owner's choice of repository license is also pending. These issues do not block the agreement proof.
