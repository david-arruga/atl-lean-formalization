# Classical ATL proof roadmap

[Mission](MISSION.md) · [Scope](SCOPE.md) · [Catalogue of statements and evidence](THEOREM_CATALOGUE.md) · [Review status](PROGRESS.md)

The four literature reviews support keeping the original grammar, history-based strategic semantics, finite tables, fixed-point theorems and completeness proof. The first missing public result connects two already verified decision procedures. The largest remaining obligations concern exact signatures, representations and machine costs. None of the four reviews establishes a need to rebuild the semantic core.

This is a proposed order for the next proofs. The catalogue records what has actually been proved. A proof of one formulation can close a second entry only through a checked implication with the right hypotheses.

## First Lean checkpoint

Add `ATL/Satisfiability/Agreement.lean`. For positive k, show that elimination accepts exactly the formulas having a finite table witness. Then show that `Satisfiability.check` returns true exactly when `rejects` returns false. Use the existing finite model theorem, extract a base atom from the syntax where needed, and keep the zero-player counterexample. Both algorithms remain independently usable.

The [audit diagnostic](docs/audit-2026-12-13.md#signature-agreement-and-counterexample) used a supplied base atom. The [public contract and tests](docs/implementation-contracts.md#the-first-change-to-verify) specify the stronger interface, examples, imports and axiom checks. Export the result through `ATL.lean` and update `Audit.lean`. Agreement gives a correctness bridge for the upper bound. It gives no running time.

## Proof order and acceptance criteria

1. **Agreement and support.** After the first checkpoint, prove preservation under renaming and dummy players, then bundle unnamed players into one outside player. Prove the reverse satisfiability implications as well. Test the [empty support and positive signature cases](docs/implementation-contracts.md#signature-and-invalid-input-policy) before comparing the four decision languages.
2. **Strategic duals.** Relate state responses and completing moves by their successors. Derive the dual fixed points and co-strategy statements for failed G and U. Check the order of quantifiers against simultaneous play. Use finite ranks only under justified hypotheses. See [co-strategies](docs/co-strategies.md).
3. **Common inputs and machines.** Fix the [binary formats](docs/implementation-contracts.md#a-reproducible-encoding-proposal), including malformed words. Prove parser and writer laws, resource accounting, reduction composition and complement closure. Keep [machine definitions](docs/machine-choice.md#common-machine-interface) independent of ATL. Pin assumptions before writing either half of a completeness proof.
4. **Upper bounds.** For explicit model checking, prove polynomial time on words and independently the [indexed whole-region bound](docs/model-checking-plan.md), including preprocessing and every formula occurrence. For satisfiability, implement and charge [type elimination](docs/satisfiability-upper-bounds.md) on words. Include table construction, storage access, matching, all rounds and termination. Count every cost even if a different argument replaces SAT-029.
5. **Lower bounds.** Prove the [local computation lemma](docs/machine-choice.md#one-local-computation-lemma) once. Emit the explicit two-player reachability game in log space. Separately emit the finite serial AX and AG instance in polynomial time and transport it to each ATL signature. Prove semantic equivalence, valid output and writer costs on all source words. The [finite diagnostics](docs/synthesis-checks.md) only test parts of these constructions.
6. **Classifications.** Combine MC-006 and MC-007 for the same explicit language. Combine SAT-009, SAT-011 and the appropriate translations for each positive-player convention. Prove fixed-player validity with [guarded complementation](docs/implementation-contracts.md#validity-and-complements). Check the final theorem statements against their references and document any representation differences.
7. **Additional results.** Keep the comparisons and counterexamples below in the research programme. They can proceed as soon as their own prerequisites hold. Revisit sources and missing claims after each group. No claim of exhaustive coverage follows from finishing a fixed list.

## How to read the inventory

| Role | Definitions | Proved | Partial | Open | Total |
|---|---:|---:|---:|---:|---:|
| Core | 5 | 49 | 9 | 7 | 70 |
| Route | 0 | 10 | 2 | 4 | 16 |
| Comparison | 0 | 0 | 6 | 21 | 27 |
| Test | 0 | 3 | 0 | 2 | 5 |
| Total | 5 | 62 | 17 | 34 | 118 |

- **Core** sets the reference targets for classical ATL on explicit CGSs, including the agreed complexity and signature results. The 16 partial or open entries are FP-007, FP-008, FP-012, MC-005–008, SAT-009, SAT-011, SAT-013–018 and SAT-024.
- **Route** identifies intermediate results and alternative proofs. The proposed proofs use the arena, elimination and CTL transfer groups. Within these groups SAT-025 needs a writer, SAT-010 supplies an existing special case and SAT-029 is a useful estimate. A direct proof from a machine does not settle a theorem about a different reduction source.
- **Comparison** marks independent results, variants and extensions. They remain visible even when the original-language proofs do not need them. For example, [abstract validity](docs/implementation-contracts.md#abstract-validity-and-source-safeguards) and exact representation have different hypotheses.
- **Test** marks mathematical counterexamples. Retain them as checks on changes to definitions or hypotheses.
- **Interface** marks four groups of additional obligations without separate catalogue identifiers. Their proofs are required by the selected approach. Their absence from the counts is one reason the counts cannot estimate the work remaining.

## Dependency map

Read each row after the groups in its third column. These are grouped planning dependencies. A proof can use just one result from an earlier group. The table does not prescribe Lean imports. Each [catalogue](THEOREM_CATALOGUE.md) identifier occurs in exactly one group. An en dash abbreviates a consecutive range in the same family.

| Group | Role | Read after | Catalogue IDs | Result or obligation |
|---|---|---|---|---|
| Foundation | Core | — | SEM-001–012, SEM-015, SEM-017 | Games, paths, original syntax, derived connectives, next and coalition laws |
| Regions | Core | Foundation | FP-001–006, FP-009 | Extremal fixed points, finite layers, memory and turn-based laws |
| Duality | Core | Regions | SEM-013–014, FP-007–008, FP-012 | Dual modalities and co-strategies responding to proposals |
| Separation | Core | Regions | FP-010–011, EXP-003–004 | Strategic release and the boundary of original ATL |
| Equivalence | Core | Regions | EQ-001–005, EXP-001–002 | Bisimulation, unfolding, contexts and CTL |
| Calculus | Core | Regions | DED-001–017 | Hilbert soundness, model existence, finite completeness and substitution |
| Evaluation | Core | Regions | MC-001 | Finite formula evaluator and its truth region |
| Certificates | Core | Calculus, Evaluation | SAT-001–002 | Typed masks, decision with evidence and checked refutations |
| Arena | Route | Regions | MC-002–004 | Two-stage arena, counters and objective bounds |
| Elimination | Route | Regions | SAT-003–008, SAT-029 | Type elimination, semantic correctness and matching budgets |
| Agreement | Interface | Certificates, Elimination | — | Export the positive-player bridge and both answers, including their polarity |
| Support | Core | Regions | SAT-015–016 | Renaming, dummy players, outsider product and support |
| Encoding | Interface | Foundation | — | Total word decoders, validity of instances and round trips |
| Machines | Interface | — | — | Deterministic time, log-space writers and reductions on binary words |
| Cell values | Interface | Machines | — | Local deterministic computation and the ranked cell lemma |
| Indexed time | Core | Arena, Evaluation, Encoding | MC-005 | Indexed all-states evaluator with charged setup |
| Polynomial membership | Core | Evaluation, Encoding, Machines | MC-006 | Uniform polynomial membership for explicit model checking |
| Reachability hardness | Core | Cell values, Encoding, Foundation | MC-007 | Fixed two-player reachability hardness by a log-space writer |
| Model checking | Core | Polynomial membership, Reachability hardness | MC-008 | P-completeness on the same input language |
| Satisfiability time | Core | Agreement, Encoding, Machines | SAT-009 | Uniform exponential-time decision by elimination |
| CTL hardness | Core | Cell values, Encoding, Equivalence | SAT-011 | EXPTIME-hardness of finite serial AX and AG satisfiability |
| CTL transfer | Route | CTL hardness, Equivalence, Encoding, Support | SAT-010, SAT-025 | One-player CTL and the mask-preserving transfer with support padding |
| Fixed and supplied | Core | Satisfiability time, CTL transfer | SAT-013–014 | EXPTIME-completeness for each fixed positive signature and the supplied problem |
| Tight and general | Core | Fixed and supplied, Support | SAT-017–018 | EXPTIME-completeness for tight and general signatures |
| Validity | Core | Fixed and supplied, Calculus | SAT-024 | Fixed-player finite validity via encoded negation and complement closure |
| Image-finite games | Comparison | Regions | FP-013 | Extend positional truth to image-finite games |
| μ-calculus | Comparison | Separation, Regions | EXP-005–006 | Alternation-free alternating μ-calculus embedding and strictness |
| Long-run properties | Comparison | Equivalence | EXP-007 | Recurrence and persistence separation |
| Frame laws | Comparison | Foundation | REP-001, REP-008 | Playability and localization on abstract frames |
| Representation | Comparison | Frame laws | REP-002, REP-007 | Exact representation and the cofinite obstruction |
| Abstract validity | Comparison | Frame laws, Calculus | REP-003 | Validity on playable models via abstract soundness |
| Structures | Comparison | Equivalence | REP-004–005, EQ-006 | Model-wide ATS and CGS translations, their costs and fixed-coalition relations |
| Moore | Comparison | Calculus | REP-006 | Moore synchronous frames |
| Alternative inputs | Comparison | Structures, Machines, Encoding | MC-009–011 | Circuit, implicit-game and ATS classifications on their own encodings |
| Flat | Comparison | Encoding, Support, Machines | SAT-021, SAT-026 | Tight flat and next-only fragments |
| One letter | Comparison | Fixed and supplied, CTL transfer | SAT-022 | Single-variable satisfiability |
| Embedding | Comparison | Regions, Calculus | SAT-023 | Equisatisfiable translation of full original ATL to one letter |
| Branching | Comparison | Foundation | SAT-028 | Many required successor labels with independent players |
| Automata | Comparison | Calculus, Regions | SAT-012, SAT-030 | Alternating tree language and nonemptiness with a fixed player count |
| Hintikka | Comparison | Regions, Support | SAT-019–020 | Hintikka structures and tableau completeness |
| Bounded games | Comparison | Image-finite games | FP-014–015 | Bounded evaluation games on the shared language and an infinite-branching test |
| Alternating graph | Route | Machines | MC-012 | Alternative P-hard source via alternating logarithmic space |
| Compact circuits | Route | Encoding, Machines | MC-013, SAT-031 | Alternative source via addressed circuits |
| Markers | Route | CTL hardness | SAT-027 | Alternative to importing the one-letter CTL result |
| Counterexamples | Test | Foundation | SEM-016, SEM-018–019, FP-016 | Merged moves, overlapping promises, simultaneous choices and distinct safety witnesses |
| Fixed coalition | Test | Foundation | EQ-007 | Row matching can miss the complementary column power |

## Evidence for a completed checkpoint

Record the cited statement, its Lean specialization, a distinguishing example where applicable, the public name and a link to the declaration. Build the project, replay the expanded module set and inspect transitive assumptions against the [audit baseline](docs/audit-2026-12-13.md). Update the catalogue and progress counts together. A finite experiment, a paper argument or a successful import alone cannot change a row to Proved.
