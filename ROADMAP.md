# Classical ATL proof roadmap

[Mission](MISSION.md) · [Scope](SCOPE.md) · [Catalogue of statements and evidence](THEOREM_CATALOGUE.md) · [Review status](PROGRESS.md)

The four literature reviews support keeping the original grammar, history-based strategic semantics, finite tables, fixed-point theorems and completeness proof. The first public bridge now connects the two verified decision procedures. The remaining comparisons include representations, fragments and alternative machine models. None of the four reviews establishes a need to rebuild the semantic core.

This is a proposed order for the next proofs. The catalogue records what has actually been proved. A proof of one formulation can close a second entry only through a checked implication with the right hypotheses.

## First Lean checkpoint

[Agreement](ATL/Satisfiability/Agreement.lean) connects finite satisfiability to elimination for all signatures, including the zero-player exception. The [agreement and support note](docs/player-support.md) explains the Boolean polarity, the construction for outside players and the verified general decision. [Audit.lean](Audit.lean) checks these results and examples. Runtime bounds are separate.

## Proof order and acceptance criteria

The [decision record](docs/research-decisions.md) explains the distinct upper-bound routes, the direct lower bound and when to revisit the proof strategy.

1. **Agreement and support.** The semantic results are verified, including arbitrary strict extensions and empty support. The typed general decision uses one extra mask position. [Tight support enumeration](ATL/Satisfiability/Tight.lean) is also verified. The tight conversion has a quadratic bound after indexing.
2. **Strategic duals.** The [two forms of co-strategy](docs/co-strategies.md), the dual fixed points and the positional result on image-finite games are verified. The timing counterexample is also checked. The [finite-clock comparison](ATL/Model/FiniteEvaluation.lean) covers both roles.
3. **Common inputs and machines.** [Formula words](docs/binary-formulas.md) have verified readers, size bounds, SAT and validity specifications. The [explicit pointed game format](docs/binary-games.md) has verified round trips, exact length and a semantic decision on arbitrary words. Deterministic time and complement closure are verified. The finite boundary is verified. The [transducer interface](docs/transducers.md) includes general time and output bounds. Prove concrete writer resource bounds and reduction composition. Keep [machine definitions](docs/machine-choice.md#common-machine-interface) independent of ATL.
4. **Upper bounds.** The [word decision](docs/explicit-completeness.md) is in P. The [indexed whole-region bound](docs/ahk52.md) now covers all formula occurrences with a separate dense preparation theorem. [SATFullDecision.membership](ATL/Complexity/SATFullDecision.lean) proves supplied-signature SAT in EXPTIME. Both signature conversions have verified tape budgets.
5. **Lower bounds.** The [local computation lemma](docs/machine-choice.md#one-local-computation-lemma) holds on the integer tape and on the [bounded circular simulation](docs/machine-choice.md#verified-finite-boundary) for both reductions. The [reachability game](ATL/Complexity/ClaimTruth.lean) has a verified fixed-query semantics. Its [numbered table and binary map](docs/claim-numbering.md) are verified. The [stream specification](docs/claim-numbering.md#sequential-emission) preserves all output bits and has logarithmic loop counters. The [full writer](docs/transducers.md#complete-reduction) proves MC-007. The finite serial AX and AG writer now covers fixed and supplied signatures. [Direct reductions](ATL/Complexity/TightHard.lean) also establish tight and general hardness. The [finite diagnostics](docs/synthesis-checks.md) only test parts of these constructions.
6. **Classifications.** MC-008 follows from MC-006 and MC-007 for the same explicit language. SAT-013 and SAT-014 are proved for fixed and supplied signatures on finite CGSs. SAT-024 follows from [guarded complementation](docs/machine-choice.md#finite-validity) and the negated writer. [General satisfiability](ATL/Complexity/GeneralComplete.lean) is EXPTIME-complete. [Tight satisfiability](ATL/Complexity/TightComplete.lean) is also EXPTIME-complete. Check the final theorem statements against their references and document any representation differences.
7. **Additional results.** Keep the comparisons and counterexamples below in the research programme. They can proceed as soon as their own prerequisites hold. Revisit sources and missing claims after each group. No claim of exhaustive coverage follows from finishing a fixed list.

## How to read the inventory

| Role | Definitions | Proved | Partial | Open | Total |
|---|---:|---:|---:|---:|---:|
| Core | 5 | 65 | 0 | 0 | 70 |
| Route | 0 | 12 | 0 | 4 | 16 |
| Comparison | 0 | 16 | 2 | 9 | 27 |
| Test | 0 | 5 | 0 | 0 | 5 |
| Total | 5 | 98 | 2 | 13 | 118 |

- **Core** sets the reference targets for classical ATL on explicit CGSs, including the agreed complexity and signature results. All 65 claims have proofs under the conventions of the individual rows.
- **Route** identifies intermediate results and alternative proofs. The proposed proofs use the arena, elimination and CTL transfer groups. Within these groups SAT-025 supplies timed serial transfers, SAT-010 supplies an existing special case and SAT-029 counts shared matching tests. A direct proof from a machine does not settle a theorem about a different reduction source.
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
| Satisfiability time | Core | Agreement, Encoding, Machines | SAT-009 | [Deterministic EXPTIME upper bound](ATL/Complexity/SATFullDecision.lean) proved on arbitrary words with the [complete witness and elimination clock](docs/satisfiability-upper-bounds.md#full-binary-decision) |
| CTL hardness | Core | Cell values, Encoding, Equivalence | SAT-011 | [Finite serial AX and AG translation](ATL/Complexity/HardReduction.lean) proved. [Polynomial binary length](ATL/Complexity/HardPolynomial.lean) proved. [Hardness](ATL/Complexity/SerialHardness.lean) proved with a logarithmic-space writer |
| CTL transfer | Route | CTL hardness, Equivalence, Encoding, Support | SAT-010, SAT-025 | One-player CTL and the mask-preserving transfer with support padding |
| Fixed and supplied | Core | Satisfiability time, CTL transfer | SAT-013–014 | [Supplied finite CGS completeness](ATL/Complexity/SuppliedComplete.lean) proved. [Each fixed positive signature](ATL/Complexity/FixedComplete.lean) proved |
| Tight and general | Core | Fixed and supplied, Support | SAT-017–018 | [Both lower bounds proved](ATL/Complexity/TightHard.lean). [General membership proved](ATL/Complexity/GeneralDecision.lean). [Tight membership proved](ATL/Complexity/TightDecision.lean) |
| Validity | Core | Fixed and supplied, Calculus | SAT-024 | [Fixed-player finite validity proved EXPTIME-complete](ATL/Complexity/ValidComplete.lean) |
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

## Classical ATL coverage after the core

The [fifth literature review](docs/coverage-review-5.md) proposes priorities for the 32 entries unresolved at block 1165, three candidate consequences and a stopping rule. Keep the distinctions between semantic preservation, indexed running time and binary complexity explicit throughout.

## Core checkpoint

The [Phase I review](docs/phase-one-priorities.md) records the [one-letter results](docs/atl27-07.md), [source comparison](docs/atl27-08.md) and [decision point](ESTADO.md#next-block). [ATL27-06](docs/atl27-06.md) settles tight flat X, flat original ATL and flat X,U,R, proves the one-letter CTL reduction and isolates a composition obligation for SAT-022. [ATL27-05](docs/atl27-05.md) closes MC-010 for ordered guards and gives the typed three-block reduction for SAT-026. MC-011 has physical upper and lower bounds for the promised predecessor problem and total listed checking with either grammar. [ATL26-03](docs/atl26-03.md) proves optimal table and guard-tree bounds using explicit cost conventions. [ATL26-02](docs/atl26-02.md) completes the indexed tree clock and the predecessor circuits. Four guarded translation bounds hold with explicit representations. A [family of games](docs/atl26-02.md#why-the-cost-of-a-table-entry-matters) separates keyed pricing from unit entries for variable signatures. [ATL26-01](docs/atl26-01.md) proves positional extraction, analyzes a distinct prepared input and supplies a Büchi nonemptiness solver with partial cost accounting. [ATL25-02](docs/atl25-02.md) establishes the timed serial reductions and the Hintikka correspondence. An inclusion-minimal expansion can prevent realization in the literal tableau. [ATL25-01](docs/atl25-01.md) establishes the Moore comparison, finite-clock semantics, alternating tree language and shared matching count.

18 December 2026 · [Verification record](PROGRESS.md#tight-satisfiability-and-core-inventory)

The 70 core entries have five definitions and 65 proved claims. All four finite CGS satisfiability languages have EXPTIME-completeness proofs. [Tight](ATL/Complexity/TightComplete.lean) and [general](ATL/Complexity/GeneralComplete.lean) differ even on empty support. [Fixed](ATL/Complexity/FixedComplete.lean) and [supplied](ATL/Complexity/SuppliedComplete.lean) differ in where the signature is chosen. The [validity theorem](ATL/Complexity/ValidComplete.lean) fixes a positive player count. For model checking, preserve the distinction between [indexed time](docs/ahk52.md) and [binary decision complexity](docs/explicit-completeness.md).

The review matched the 118 catalogue IDs to the dependency map without overlaps or omissions. The four interface groups have no catalogue IDs. Outside the core, 42 entries are proved and the following 6 remain after ATL27-08. The [finite-premise example](docs/coverage-review-5.md#limits-of-completeness-for-sets-of-premises) clarifies DED-016 without adding an ID.

| Role | Partial | Open |
|---|---|---|
| Route | None | MC-012–013, SAT-031 |
| Comparison | REP-004–005, SAT-020 | None |
| Test | None | None |

The [numbered pair](docs/coalition-refinement.md#numbered-comparison-words) has a polynomial length bound. The [full writer](docs/coalition-refinement.md#comparison-hardness-and-finite-sweeps) has a physical log-space bound. The [fixed-coalition test](docs/model-representations.md#which-coalitions-must-be-matched) is proved. The pointwise simulation and bisimulation results distinguish the coalition families. The [arrival construction](docs/model-representations.md#cgs-to-ats-with-coverage-of-every-state) covers both carriers. Keep output size, encoded costs and relation-testing complexity separate from semantic preservation. The [five effectivity claims](docs/effectivity.md) are proved. The [alternation-free AMC comparison](docs/amc.md) now includes strictness. [EXP-007](docs/recurrence.md) resolves both long-run objectives. [SAT-028](docs/satisfiability-upper-bounds.md#why-varying-the-signature-matters) establishes the sharp branching bound. Of the twelve initial classical theory targets, eleven are proved. The [listed ATS compiler](docs/listed-ats.md) now constructs and validates the reverse translation from binary words. [Source traversal](docs/listed-ats.md#source-traversal) accounts for bits pulled and completed directories on all paths. [Local reading costs](docs/listed-ats.md#local-reader-work) include prefix copies and partial list work. [Index arithmetic](docs/listed-ats.md#index-arithmetic) now has digit-level bounds. [Header preparation](docs/listed-ats.md#unary-header-preparation) derives reusable widths and bounds. [Directory access](docs/listed-ats.md#directory-access) includes a bound for supplied requests. [Compiler schedules](docs/listed-ats.md#compiler-lookup-schedules) now supply ordered requests and bound local reads. [Explicit profiles](docs/listed-ats.md#explicit-profile-traversal) charge action construction and cursor reads. The [shared cursor](docs/listed-ats.md#shared-menu-cursor) bounds menu counter work. [State comparison](docs/listed-ats.md#state-identifier-comparisons) charges field positions and paired digit tests. [Proposal selection](docs/listed-ats.md#proposal-selection) accounts for initialization and countdowns. [Extensional size](docs/listed-ats.md#extensional-ats-size) controls structural bits for reduced valid ATS inputs. The [forward comparison](docs/arrival-wire.md) separates expanded and shared words. [The model translation](docs/arrival-wire.md#model-and-word-interfaces) has a physical cubic bound for shared output with explicit signature costs. The guarded word implementation has a separate sextic guarantee. The [reverse projector](docs/listed-ats.md#generating-all-projections) generates every profile and restores the directory on local tapes. The [resolver](docs/listed-ats.md#physical-intersection) independently checks the selected stream. The [reverse machine](docs/listed-ats.md#reverse-model-machine) now proves the exponential bound from a reduced pointed model with explicit alphabet cost. The [literal output comparison](docs/arrival-wire.md#comparison-with-lmo08) proves both degrees under explicit conventions. Preserve the signature qualification. Latest EQ-006 checkpoint · [Fixed cap comparison on arbitrary words](docs/coalition-refinement.md#fixed-cap-comparison-on-arbitrary-words). Previous checkpoints · [Physical decision and cap separation](docs/coalition-refinement.md#physical-decision-and-cap-separation), [Physical comparison stage](docs/coalition-refinement.md#physical-comparison-stage), [Nested move tests](docs/coalition-refinement.md#nested-move-tests), [Framed matrix reads](docs/coalition-refinement.md#framed-matrix-reads), [Physical menus from comparison words](docs/coalition-refinement.md#physical-menus-from-comparison-words), [Physical grouping of a row](docs/coalition-refinement.md#physical-grouping-of-a-row), [Stable coalition grouping](docs/coalition-refinement.md#stable-coalition-grouping), [Unary state fields](docs/coalition-refinement.md#unary-state-fields), [Initial matrix from raw input](docs/coalition-refinement.md#initial-matrix-from-raw-input), [Parallel field preparation](docs/coalition-refinement.md#parallel-field-preparation), [Separating explicit rows](docs/coalition-refinement.md#separating-explicit-rows), [Restoring instruction writers](docs/coalition-refinement.md#restoring-instruction-writers), [Synchronous matrix execution](docs/coalition-refinement.md#synchronous-matrix-execution), [Validation of both systems](docs/coalition-refinement.md#validation-of-both-systems), [Physical comparison reader](docs/coalition-refinement.md#physical-comparison-reader), [Comparison reader](docs/coalition-refinement.md#comparison-reader) and [Source determinacy](docs/coalition-refinement.md#source-determinacy). The [signature lower bounds](docs/arrival-wire.md#uniform-signature-obstructions) separate unrestricted binary output and extensional set size. The [fixed-cap comparison](docs/coalition-refinement.md#scope-of-the-fixed-cap-result) settles EQ-006 for the classical ATL scope. REP-004 now has a [cubic physical compact translation](docs/physical-compaction.md) in the original bits, including the variable signature. The [two representation minima](docs/minimum-and-readout.md) show why renumbering the plain dictionary cannot remove the worst-case player factor. [Direct generation](docs/direct-generation.md) separates profile counts from two exact physical row clocks. [Radix extraction](docs/radix-extraction.md) covers functional game extraction and physical labels, shared selection and individual requests. The [physical radix driver](docs/radix-driver.md) charges the initial layout, inline traversal, table advance and counter preparation through dictionary emission. The [direct compiler](docs/rep004-correspondence.md) now preserves the start and references and emits the complete preamble and dictionary. Next justify the signature and table pricing for both literal endpoints before any new implementation. Retain the distinction between the compact code and the extensional cost of every membership in LMO08.

## Evidence for a completed checkpoint

Record the cited statement, its Lean specialization, a distinguishing example where applicable, the public name and a link to the declaration. Build the project, replay the expanded module set and inspect transitive assumptions against the [audit baseline](docs/audit-2026-12-13.md). Update the catalogue and progress counts together. A finite experiment, a paper argument or a successful import alone cannot change a row to Proved.
