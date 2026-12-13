# Literature review and proof coverage

13 December 2026 · [Mission](MISSION.md) · [Scope](SCOPE.md) · [Theorem catalogue](THEOREM_CATALOGUE.md) · [Bibliography](BIBLIOGRAPHY.md) · [Architecture](ARCHITECTURE.md)

## Second inventory

The [bibliography](BIBLIOGRAPHY.md) now has 25 records. Selected passages were consulted in 18 works, six are leads and one checks a convention. The [audit](docs/audit-2026-12-13.md) supplies the build and axiom evidence for the unchanged Lean sources.

| Family | Definitions | Proved | Partial | Open | Total |
|---|---:|---:|---:|---:|---:|
| [Games and semantics](THEOREM_CATALOGUE.md#games-and-semantics) | 4 | 13 | 0 | 0 | 17 |
| [Fixed points, strategies and dualities](THEOREM_CATALOGUE.md#fixed-points-strategies-and-dualities) | 0 | 9 | 3 | 3 | 15 |
| [Equivalence and expressive power](THEOREM_CATALOGUE.md#equivalence-and-expressive-power) | 0 | 9 | 2 | 2 | 13 |
| [Deduction and model existence](THEOREM_CATALOGUE.md#deduction-and-model-existence) | 1 | 16 | 0 | 0 | 17 |
| [Models and alternative presentations](THEOREM_CATALOGUE.md#models-and-alternative-presentations) | 0 | 0 | 2 | 4 | 6 |
| [Model checking](THEOREM_CATALOGUE.md#model-checking) | 0 | 4 | 3 | 5 | 12 |
| [Satisfiability, validity and reductions](THEOREM_CATALOGUE.md#satisfiability-validity-and-reductions) | 0 | 9 | 6 | 10 | 25 |
| **Total** | 5 | 60 | 16 | 24 | 105 |

The catalogue links to 144 distinct Lean declarations. The first inventory contained 99 entries. This pass adds six obligations and leaves all 60 proved entries unchanged. These counts describe the inventory. They cannot estimate the percentage of ATL formalized. A local lemma and an entire complexity classification carry different amounts of work.

## Findings from the second pass

- [Fixed-formula model checking](docs/reduction-sources.md#fixed-formula-model-checking) traces MC-007 through MC-012 to alternating logarithmic space. Generating no universal sinks reconciles two source conventions. An embedded finite check covers 836,194 pointed ordered DAGs with owners and targets.
- [Satisfiability](docs/reduction-sources.md#finite-serial-ctl-satisfiability) now has a common lower-bound route for four CGS conventions. SAT-011 uses finite serial AX and AG. SAT-025 translates both with the empty coalition and adds a valid support conjunct when needed. This bypasses the [global K issue](ARCHITECTURE.md#modal-reduction). The class inclusions, reductions, encoding costs and upper bounds remain formal obligations.
- [Co-strategies](docs/co-strategies.md) separates state-valued replies from profile-valued replies and explains uniqueness of a joint play. FP-012–015 track the representation bridge, positional strategies under image-finiteness and a comparison with bounded evaluation games. The scope of the existing finite-state proof remains unchanged.

## Decisions carried forward

- Keep the original grammar. The release separation supports a possible short proof of strictness against alternation-free alternating μ-calculus (EXP-006).
- Record each equivalence’s domain. Exact representation of coalition powers and equality of validities require different proofs (REP-001–003).
- Retain the one-fresh-player reduction for membership (SAT-016). Padding the hardness instances does not decide which empty-support inputs the tight problem admits.
- Keep correctness, fine time, decision-class membership and hardness as distinct targets. Review class-level foundations before attempting unconditional complexity claims in Lean.

## Next literature pass

1. Compare AHK97 and AHK02 with later model translations. Trace the language and size measure through the CGS and ATS statements, separating truth preservation from succinctness. Check the fixed-coalition distinction in AHKV98.
2. Check the original and extended grammars in the flat and single-variable hardness arguments (SAT-021–023). The AX and AG route in SAT-025 uses many propositional variables.
3. Review prior mechanizations and corrections. Check the Coq code version against ZLS12 and LSZ14 before recording code-level coverage. Identify any machine and reduction libraries that could supply the class inclusions required by MC-012 and SAT-011.

The current phase is literature review. Development of additional Lean proofs and cost procedures is paused.
