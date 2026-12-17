# Classical ATL proof roadmap

[Mission](MISSION.md) · [Scope](SCOPE.md) · [Catalogue of statements and evidence](THEOREM_CATALOGUE.md) · [Review status](PROGRESS.md)

The four literature reviews support keeping the original grammar, history-based strategic semantics, finite tables, fixed-point theorems and completeness proof. The first public bridge now connects the two verified decision procedures. The largest remaining obligations concern exact signatures, representations and machine costs. None of the four reviews establishes a need to rebuild the semantic core.

This is a proposed order for the next proofs. The catalogue records what has actually been proved. A proof of one formulation can close a second entry only through a checked implication with the right hypotheses.

## First Lean checkpoint

[Agreement](ATL/Satisfiability/Agreement.lean) connects finite satisfiability to elimination for all signatures, including the zero-player exception. The [agreement and support note](docs/player-support.md) explains the Boolean polarity, the construction for outside players and the verified general decision. [Audit.lean](Audit.lean) checks these results and examples. Runtime bounds are separate.

## Proof order and acceptance criteria

The [decision record](docs/research-decisions.md) explains the distinct upper-bound routes, the direct lower bound and when to revisit the proof strategy.

1. **Agreement and support.** The semantic results are verified, including arbitrary strict extensions and empty support. The typed general decision uses one extra mask position. [Tight support enumeration](ATL/Satisfiability/Tight.lean) is also verified. Running times remain open.
2. **Strategic duals.** The [two forms of co-strategy](docs/co-strategies.md), the dual fixed points and the positional result on image-finite games are verified. The timing counterexample is also checked. The comparison with clocked semantic games remains independent.
3. **Common inputs and machines.** [Formula words](docs/binary-formulas.md) have verified readers, size bounds, SAT and validity specifications. The [explicit pointed game format](docs/binary-games.md) has verified round trips, exact length and a semantic decision on arbitrary words. Deterministic time and complement closure are verified. The finite boundary is verified. The [transducer interface](docs/transducers.md) includes general time and output bounds. Prove concrete writer resource bounds and reduction composition. Keep [machine definitions](docs/machine-choice.md#common-machine-interface) independent of ATL.
4. **Upper bounds.** The [word decision](docs/explicit-completeness.md) is in P. The [indexed whole-region bound](docs/ahk52.md) now covers all formula occurrences with a separate dense preparation theorem. For satisfiability, implement and charge [type elimination](docs/satisfiability-upper-bounds.md) on words. Include table construction, storage access, matching, all rounds and termination. Count every cost even if a different argument replaces SAT-029.
5. **Lower bounds.** The [local computation lemma](docs/machine-choice.md#one-local-computation-lemma) holds on the integer tape and on the [bounded circular simulation](docs/machine-choice.md#verified-finite-boundary) for both reductions. The [reachability game](ATL/Complexity/ClaimTruth.lean) has a verified fixed-query semantics. Its [numbered table and binary map](docs/claim-numbering.md) are verified. The [stream specification](docs/claim-numbering.md#sequential-emission) preserves all output bits and has logarithmic loop counters. The [full writer](docs/transducers.md#complete-reduction) proves MC-007. Separately emit the finite serial AX and AG instance in polynomial time and transport it to each ATL signature. Prove semantic equivalence, valid output and writer costs on all source words. The [finite diagnostics](docs/synthesis-checks.md) only test parts of these constructions.
6. **Classifications.** MC-008 follows from MC-006 and MC-007 for the same explicit language. Combine SAT-009, SAT-011 and the appropriate translations for each positive-player convention. Prove fixed-player validity with [guarded complementation](docs/implementation-contracts.md#validity-and-complements). Check the final theorem statements against their references and document any representation differences.
7. **Additional results.** Keep the comparisons and counterexamples below in the research programme. They can proceed as soon as their own prerequisites hold. Revisit sources and missing claims after each group. No claim of exhaustive coverage follows from finishing a fixed list.

## How to read the inventory

| Role | Definitions | Proved | Partial | Open | Total |
|---|---:|---:|---:|---:|---:|
| Core | 5 | 58 | 6 | 1 | 70 |
| Route | 0 | 10 | 2 | 4 | 16 |
| Comparison | 0 | 2 | 5 | 20 | 27 |
| Test | 0 | 4 | 0 | 1 | 5 |
| Total | 5 | 74 | 13 | 26 | 118 |

- **Core** sets the reference targets for classical ATL on explicit CGSs, including the agreed complexity and signature results. The seven partial or open entries are SAT-009, SAT-011, SAT-013–014, SAT-017–018 and SAT-024.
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
| Agreement | Interface | Certificates, Elimination | — | Verified positive-player bridge and equality with the correct polarity |
| Support | Core | Regions, Calculus | SAT-015–016 | Renaming, dummy players, outsider product and support |
| Encoding | Interface | Foundation | — | Formula and pointed-game words verified, including length and semantic decisions. |
| Machines | Interface | — | — | Deterministic time, complement closure, transducer semantics and configuration bounds verified. Concrete writers and composition pending. |
| Cell values | Interface | Machines | — | Integer simulation, backward claims, finite boundary and clock bounds verified. |
| Indexed time | Core | Arena, Evaluation, Encoding | MC-005 | [Shared table and graph programs](docs/indexed-graph.md) verified. [Endpoint production and result storage](docs/direct-endpoints.md) verified. [X and projection](docs/strategic-next.md) have primitive bounds. [G, strong U and Boolean calls](docs/strategic-worklist.md) verified. [Row programs](docs/indexed-writer.md) verified. [Menu setup and reuse](docs/menu-preparation.md) verified. [Formula compilation and fetch](docs/formula-fetch.md) verified. [Flat label access](docs/label-addressing.md) verified. [Compiler stack capacity](docs/compiler-stack.md) proved. [Indexed product bound](docs/ahk52.md) proved. Physical handle and allocation refinements remain independent. |
| Polynomial membership | Core | Evaluation, Encoding, Machines | MC-006 | [Proved on all binary words](docs/explicit-completeness.md#first-halt-on-arbitrary-words), including validation, indexing, temporal execution and readout. |
| Reachability hardness | Core | Cell values, Encoding, Foundation | MC-007 | Proved by [ChallengeBlock.hard](ATL/Complexity/ChallengeBlock.lean) for the fixed-query restriction and the general explicit language. |
| Model checking | Core | Polynomial membership, Reachability hardness | MC-008 | [Proved on the same language](ATL/Complexity/ExplicitComplete.lean) under logarithmic-space many-one reductions. |
| Satisfiability time | Core | Agreement, Encoding, Machines | SAT-009 | [Elimination controller and acceptance](ATL/Complexity/SATPruneMachine.lean) verified. [Encoded successor search](ATL/Complexity/SATVoteTape.lean) verified. [Child scan](ATL/Complexity/SATChildSearch.lean) verified given a matching visitor. [Paired controller](ATL/Complexity/SATPairDecision.lean) integrated. [Concrete fragment](ATL/Complexity/SATPairFragment.lean) verified. [Guarded matching](ATL/Complexity/SATSlotMatch.lean) and [one-slot decision without eventualities](ATL/Complexity/SATSingleDecision.lean) verified. [Fixed slot counts with a common nonempty proper coalition](ATL/Complexity/SATCommonDecision.lean) covered without eventuality claims. [Variable indices and nonempty proper coalition checks](ATL/Complexity/SATRegisterTeams.lean) verified. [Coalition equality](ATL/Complexity/SATSameTeam.lean) and [bounded dispatch](ATL/Complexity/SATBoundedDecision.lean) verified. [Uniform binary decision](ATL/Complexity/SATUniformCommon.lean) verified for positive slot counts with a shared nonempty proper coalition and no eventuality claims. [Profile enumeration and direct signed matching](ATL/Complexity/SATProfileSearch.lean) verified with size and visitor assumptions. [Size extraction](ATL/Complexity/SATSizePrepare.lean) and [physical guards](ATL/Complexity/SATGuardContract.lean) verified separately. [General next](ATL/Complexity/SATAdapterNext.lean) and [binary decision without eventuality claims](ATL/Complexity/SATAdapterDecision.lean) verified for arbitrary coalitions and slot counts. [Witness layers](ATL/Complexity/SATWitnessLayers.lean) and [restricted scans](ATL/Complexity/SATWitnessScan.lean) verified. [Physical witness cell](ATL/Complexity/SATDirectionLayer.lean) verified on prepared layers. Layer traversal, storage and integration remain |
| CTL hardness | Core | Cell values, Encoding, Equivalence | SAT-011 | EXPTIME-hardness of finite serial AX and AG satisfiability |
| CTL transfer | Route | CTL hardness, Equivalence, Encoding, Support | SAT-010, SAT-025 | One-player CTL and the mask-preserving transfer with support padding |
| Fixed and supplied | Core | Satisfiability time, CTL transfer | SAT-013–014 | EXPTIME-completeness for each fixed positive signature and the supplied problem |
| Tight and general | Core | Fixed and supplied, Support | SAT-017–018 | EXPTIME-completeness for tight and general signatures |
| Validity | Core | Fixed and supplied, Calculus | SAT-024 | Fixed-player finite validity via encoded negation and complement closure |
| Image-finite games | Comparison | Regions, Duality | FP-013 | Extend positional truth to image-finite games |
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
