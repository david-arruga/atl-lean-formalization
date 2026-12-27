# Literature review and proof coverage

27 December 2026 · [Mission](MISSION.md) · [Scope](SCOPE.md) · [Theorem catalogue](THEOREM_CATALOGUE.md) · [Bibliography](BIBLIOGRAPHY.md) · [Architecture](ARCHITECTURE.md)

## ATL27-08 · Fidelity of the one-letter results

27 December 2026 · [Results](docs/atl27-08.md) · [Verification](sessions/20261227T181856-1649774a.md) · 118 IDs, 5 definitions, 107 proved, 3 partial and 3 open. [Decision point](ESTADO.md#next-block)

**Verified inputs.** [1eb723fa](https://github.com/david-arruga/atl-lean-formalization/commit/1eb723fa3e977c233f3d66565d66285eacb4b414) · Lean 4.33.1 · 86,925 roots · 93,583 declarations visited · 13,721 matched axiom reports · 3,099 replayed modules. Only `propext`, `Classical.choice` and `Quot.sound` occurred. [Command records](sessions/20261227T181856-1649774a.json). No pending recovery.

The review adds typed and all-word comparisons, a sparse self-map, literal output and an executable reader. The physical reductions and arbitrary-menu semantics are checked in Lean. The [guard test](ATL/Satisfiability/SingleGuard.lean) identifies a problem for a direct adaptation of the attachment argument. The full translation uses fixed-length blocks. Fourteen separate diagnostics include the actual dependency paths and exact coalition masks. The catalogue counts are unchanged.

## ATL27-07 · Single-variable ATL

27 December 2026 · [Results](docs/atl27-07.md) · [Verification](sessions/20261227T171938-7536cde5.md) · 118 IDs, 5 definitions, 107 proved, 3 partial and 3 open. [Handoff](ESTADO.md#next-block)

**SAT-022 · Proved.** [Single.complete](ATL/Complexity/MarkerComplete.lean) gives EXPTIME-completeness on binary words with exactly one declared letter for every fixed positive signature. [StackPort.target](ATL/Complexity/PortTarget.lean) provides the missing physical input. One timed transducer supplies the output and both headers in Single.singleRun. [decodedRun](ATL/Complexity/BlockEndpoint.lean) recovers a tree with empty player support even on no-instances.

**SAT-023 · Proved.** [BlockWriter.embedding](ATL/Complexity/BlockEndpoint.lean) handles arbitrary original ATL, retaining the player signature and support. [Plan menus](ATL/Satisfiability/BlockMenus.lean), [fixed-point transfer](ATL/Satisfiability/BlockWindow.lean) and [both directions](ATL/Satisfiability/BlockEquivalence.lean) justify the model change. [Primitive input](ATL/Complexity/BlockPrimitiveReduction.lean) includes falsity and implication, even with no source variables.

[0da5c197](https://github.com/david-arruga/atl-lean-formalization/commit/0da5c197d10c0639a6ad748b01f35a5289af828b) · Lean 4.33.1 · 86,118 roots · 92,733 declarations visited · 13,499 matched axiom reports · 3,057 replayed modules. Only `propext`, `Classical.choice` and `Quot.sound` occurred. [Command records](sessions/20261227T171938-7536cde5.json).

## ATL27-06 · Flat satisfiability and one-letter markers

27 December 2026 · [Results](docs/atl27-06.md) · [Verification](sessions/20261227T132340-48b82c50.md) · 118 IDs, 5 definitions, 105 proved, 4 partial and 4 open. [Handoff](ESTADO.md#next-block)

**SAT-026 and SAT-021 proved.** One timed writer handles the three-block source. The upper bounds check a common root record, a universal profile and an existential response. A decisive instant per temporal objective suffices. A finite path table realizes the consistent records. The two temporal grammars preserve the original G semantics and the inclusive endpoint for R.

**SAT-027 proved and SAT-022 partial.** The one-letter reduction uses a shared countdown, a closed complement of the real states and a physical scan of every occurrence. The fixed-player decision procedure checks both headers. The three timed reductions have a common polynomial total. Producing the final answer by one transducer still requires a proof.

[6dd00100](https://github.com/david-arruga/atl-lean-formalization/commit/6dd00100ced94f9f45130e7c02a759ebef66a41a) · Lean 4.33.1 · 85,371 roots · 91,981 declarations visited · 13,342 matched axiom reports · 3,023 replayed modules. All new modules and diagnostics are included in the verification record.

## ATL27-05 · Ordered guards and tight flat X

27 December 2026 · [Results](docs/atl27-05.md) · [Verification](sessions/20261227T122158-2838efa6.md) · 118 IDs, 5 definitions, 102 proved, 4 partial and 7 open. [Handoff](ESTADO.md#next-block)

**MC-010 proved within the stated scope.** Full verification covers the recovered reduction and the new physical reader, validity and value proofs, adaptive controllers and timed challenge writer. The total predecessor language is Σ₂ᴾ-complete. Both guarded model-checking conventions are Δ₃ᴾ-complete. [Endpoints](ATL/Complexity/ImplicitChallengeComplete.lean)

**SAT-026 advances to partial.** [The three-block reduction](ATL/Satisfiability/FlatBoundary.lean) proves both semantic directions, support and exact syntax-tree cost. Binary reductions and upper bounds are pending.

**Verification.** [188bf9b7](https://github.com/david-arruga/atl-lean-formalization/commit/188bf9b75c5f521c2884240087959f2b92fdc273) · Lean 4.33.1 · 84,286 roots · 90,796 declarations visited · 13,039 matched axiom reports · 2,922 replayed modules. The first replay attempt on an earlier checkpoint exited 137. Three subsequent complete suites passed, including the final one.

## ATL27-04 · Physical ATS decisions and implicit games

27 December 2026 · [Results](docs/atl27-04.md) · [Verification](sessions/20261227T040133-40c48f2b.md) · 118 IDs, 5 definitions, 101 proved, 4 partial and 8 open. [Handoff](ESTADO.md#next-block)

**MC-011 proved for its stated scope.** The previous verifier is integrated. The total syntax and illegality tests allow one fixed sequential verifier to reject bad frames, recover both children by their suffixes and compute the semantic fixed points. There is a separate binary comparison for strategic Release. Only the valid one-step domain receives the NP membership claim.

**MC-010 advances to partial.** Two quantified blocks suffice for typed CPre. The guarded binary reduction has two states and an exact length. A [recovery candidate](sessions/20261227T040133-40c48f2b.md#recovery-branch) adds a timed hardness map and isolates the deterministic task left in the physical upper bound.

## ATL27-03 · Physical reductions to listed games

[Results](docs/atl27-03.md) · [Verification](sessions/20261227T025737-18a05482.md) · [Handoff](ESTADO.md#next-block)

**MC-011 remains partial.** The previous flag candidate is integrated. The bounded and sequential producers generate the complete tables on finite stacks, removing both assumptions from the hardness results. The global checks include the physical deadline and prefix readers. The [separate candidate](docs/atl27-03.md#separate-recovery-branch) covers promised one-step membership and semantic invalidity of parsed words. The total listed decision still needs a physical implementation.

## ATL27-02 · Adaptive oracle computation and physical output

[Results](docs/atl27-02.md) · [Verification](sessions/20261227T003918-6fd76fbe.md) · [Handoff](ESTADO.md#next-block)

**MC-011 remains partial.** The previous oracle tape candidate is integrated. Ordinary SAT replay halts within $7565(N+1)^4$ on all packets. A finite ordinary verifier handles arbitrary hypothetical prefixes for any fixed NP oracle. Conversely a physical controller realizes each sequential verification problem with one such oracle. The indexed hardness argument therefore covers all languages satisfying `InDelta2P`. For physical hardness each reduction still requires its own stream producer. The physical upper bounds on listed inputs remain open.

[06b8a2e9](https://github.com/david-arruga/atl-lean-formalization/commit/06b8a2e970eda4ab3d2ec3a992656b1eb00d0a05) · Lean 4.33.1 · 79,533 roots · 85,974 declarations visited · 12,062 matched axiom reports · 2,678 replayed modules. The separate flag candidate [c791daa7](https://github.com/david-arruga/atl-lean-formalization/commit/c791daa7bc0af32d5adcd94aad40681ecfa863c5) reduces the remaining output to ordered membership bits. 118 IDs, 5 definitions, 100 proved, 4 partial and 9 open.

## ATL27-01 · Listed ATS model checking on words

[Results and bounds](docs/atl27-01.md) · [Verification](sessions/20261226T231518-8d20de40.md) · [Handoff](ESTADO.md#next-block)

**MC-011 remains partial.** The numbered candidate is integrated. The arbitrary-name compiler agrees bit for bit with its canonical instances. On valid one-step queries the binary certificate check takes quadratic indexed work, including parsing. The verifier reductions cover exact and bounded lengths. The SAT-relative decision on arbitrary listed words preserves malformed syntax, invalid intersections and both truth values in quartic indexed work. Sequential SAT and bounded controllers with a polynomial-time prefix verifier reduce to valid games. A machine implementation and an identification with the oracle class are pending.

The 118 catalogue entries comprise 5 definitions, 100 proved statements, 4 partial statements and 9 open statements. The cited claims and their scope are unchanged.

## ATL26-03 · Optimal translation sizes and ATS certificates

[Guarded games](docs/atl26-03.md) · [One-step queries](docs/ats-predecessors.md) · [Verification](sessions/20261226T215514-5ea62b46.md) · [Next block](ESTADO.md#next-block)

**REP-005 remains partial.** Two-sided bounds allow arbitrary bisimilar targets on the same signature. The optimal explicit entry count at implicit size $S\ge 4$ is $2^{S-4}+1$. With unit entry pricing and variable signatures, optimal unshared guard size has order $m\log m$. A separate adaptive lower bound rules out charging an arbitrary unsorted action list solely by state and guard count.

**MC-011 advances to partial.** Raw proposal intersection can contain unreachable locations. The corrected test is exact and supports short binary certificates for valid reduced listed inputs. The three-literal construction preserves satisfiability and uses polynomial space in named units. Numbering has focused evidence on a separate branch. The word reduction and the full oracle comparison remain.

Lean 4.33.1 · 70,150 roots · 76,544 declarations visited · 10,598 matched reports · 2,359 modules replayed. The catalogue has 5 definitions, 100 proved, 4 partial and 9 open.

## ATL26-02 · Automaton clock, predecessor circuits and guarded translations

26 December 2026 · [Proof details](docs/atl26-02.md) · [Verification](sessions/20261226T203250-a838ebbe.md) · [bc79cbfb](https://github.com/david-arruga/atl-lean-formalization/commit/bc79cbfbb83c777a81e3fb505969952211122778)

**Proved.** SAT-030 supplies the indexed time bound for the original Büchi nonemptiness question and concurrent satisfiability, starting from typed formulas with fixed positive player count. MC-009 supplies nonuniform AC⁰ circuits for a single explicit predecessor row with either an externally scheduled layout or a checked header.

**Partial.** REP-005 has linear and quadratic guard producers on keyed games and reduced listed ATSs. A compressed model with at most $2^S$ entries for state-plus-guard size $S$ preserves every coalition. Explicit and shared ATS output have single-exponential bounds with explicit signature prices. Counting cube edges rules out a uniform linear guard-tree bound at unit price per profile with variable signatures. The [packed candidate](https://github.com/david-arruga/atl-lean-formalization/commit/3b9f98f2db72cbd95c8241ace69976aaea8d38a7) has focused evidence for bounded players. [Full integration](ESTADO.md#next-block) remains pending.

Lean 4.33.1 · 68,650 roots · 75,031 visited declarations · 10,268 matched reports · 2,303 modules replayed. The catalogue has 5 definitions, 100 proved, 3 partial and 10 open.

## ATL26-01 · Terminal marking and tree nonemptiness

26 December 2026 · [Proof details](docs/atl26-01.md) · [Verification](sessions/20261226T191529-fefa539d.md)

SAT-020 gives a finite positional model from an open root under the explicit grand dual and empty-agenda conventions. Literal SR still loses a satisfiable input. Guarded preparation is a separate procedure with an exact tight comparison. SAT-030 advances to partial with an executable solver, nonemptiness equivalence and a single-exponential logical charge at fixed player count. The implementation clock remains incomplete. The 118 entries now include 5 definitions, 98 proved, 3 partial and 12 open.

## ATL25-02 · Serial writers and the GS09 comparison

25 December 2026 · [7455d5f9](https://github.com/david-arruga/atl-lean-formalization/commit/7455d5f91e4427dece0f6c36443279d5e66b461b) · [9c4ee9a3](https://github.com/david-arruga/atl-lean-formalization/commit/9c4ee9a3af61f6ce5b6847e1a83321326077d8c0) · [Proof details](docs/atl25-02.md) · [Verification](sessions/20261225T194444-a91fbe73.md)

**Proved.** SAT-025 supplies timed reductions from the whole finite serial AX/AG word language. SAT-019 gives both directions for partial Hintikka structures and a linear finite label vocabulary. Verified in three successive suites, ending with 65,160 roots, 71,460 visited declarations, 9,525 axiom reports and 2,202 modules replayed. The catalogue has 5 definitions, 98 proved, 2 partial and 13 open.

**Partial.** SAT-020 includes a construction bound and local preservation. The [satisfiable one-state example](ATL/Satisfiability/HintikkaMinimality.lean) has a unique inclusion-minimal state. [Marking](ATL/Satisfiability/HintikkaMarking.lean) cannot realize its until. A [separate candidate](https://github.com/david-arruga/atl-lean-formalization/commit/1a64f70a573f58a84725600f94e79a53f6710aa9) extracts a positional model under a terminal realization hypothesis. The [handoff](ESTADO.md#handoff-for-the-next-session) distinguishes this from the verified main inputs.

## ATL25-01 · Four verified results

25 December 2026 · [43a90afe](https://github.com/david-arruga/atl-lean-formalization/commit/43a90afeb230f753efb43ba5d048319024d6a97c) · [Proof notes](docs/atl25-01.md) · [Session evidence](sessions/20261225T183835-df352927.md) · [Verifier](sessions/20261225T183835-df352927.json)

REP-006 proves fixed and general satisfiability equivalence on Moore products. FP-014 compares both roles of the finitely bounded evaluation game with positional truth on image-finite games. SAT-012 supplies the positive transition formulas, run semantics, both language inclusions and nonemptiness reduction. SAT-029 links the matching-call bound to a shared execution on arbitrary words.

Lean 4.33.1 · 63,695 roots and 69,981 visited declarations · 9,315 axiom reports with exact multiplicities · 2,167 modules replayed exactly once. Only propext, Classical.choice and Quot.sound appeared. The 13 existing source warnings are unchanged. The five diagnostics were compiled and replayed separately. The [current inventory](ROADMAP.md#how-to-read-the-inventory) contains 118 unique IDs, five definitions, 96 proved, two partial (REP-004 and SAT-025) and 15 open. No scope or identifier changes.

**SAT-025 at the ATL25-01 handoff.** The isolated [candidate b28f8ed7](https://github.com/david-arruga/atl-lean-formalization/commit/b28f8ed7f74bb71bde5df0ada47274ab0059e107) proves the four word equivalences for every input and linear output lengths. At this point only focused checks had run. ATL25-02 supplied the polynomial writer.

## Moore synchronous product

24 December 2026 · Phase I · [Moore](ATL/Model/Moore.lean) · [3eab2c90](https://github.com/david-arruga/atl-lean-formalization/commit/3eab2c90c53abb158372eac67546984be1075a0a) · [Combined verification](sessions/20261224T134310-585dad4c.md#combined-verification)

A distinguished player and fallback action suffice for a split projection and local updates on the entire product. The update commutes with the transition, so the existing history theorem transfers satisfaction. The four public queries passed together with the five translation queries on Lean 4.33.1. The [test of the finite witness](sessions/20261224T134310-585dad4c.md#bridgeprobelean) and [finite obstruction](sessions/20261224T134310-585dad4c.md#fivelean) were checked separately. REP-006 remains partial pending a class-level statement with both inclusions. No scope or status changes.

## Literal translation costs

24 December 2026 · Phase I · [Cost criteria](ATL/Encoding/ListedProjectCriteria.lean) · [Decision and examples](docs/rep004-cost-tests.md) · [Verification](sessions/20261224T134310-585dad4c.md#literal-translator-verification)

Each argument uses the existing first-halt time. The forward criterion counts actual dictionary prefixes when the signature and source structure fit a linear budget. The reverse criterion separates frame length and local profile products, including repetitions. The source attribution remains partial. Lean 4.33.1 verified 9,228 queries and 2,155 module replays on 3a72f34c.

## Source comparison for REP-004

24 December 2026 · Phase I · [Standalone check](checks/Rep004Acceptance.lean) · [Matrix](docs/rep004-acceptance.md) · [Verification](sessions/20261224T124700-ad1eb15d.md#candidate-verification)

[07905f22](https://github.com/david-arruga/atl-lean-formalization/commit/07905f22563194da47f47c62c3e91b4829017e2e) adds private checks of the conditional literal and reverse costs. A family with a varying menu for every player somewhere needs more than any uniform cubic number of bits in states plus entries for the specific expanded frame. This explains why Full.active on input bits cannot be substituted for a comparison in the unit-entry measure. REP-004 remains partial under the unqualified attribution.

Lean 4.33.1 passed build, the checked dependency walk, Audit and global replay on fingerprint 2e1acc54. The 9,223 reports matched 9,221 distinct names with multiplicity and all 2,154 ATL modules replayed once. The separate diagnostic also passed its four axiom queries, dependency walk and replay. No public import, catalogue status or convention changed.

## Direct compact compiler

24 December 2026 · REP-004 · Block 1859 · [e0d0fab9](https://github.com/david-arruga/atl-lean-formalization/commit/e0d0fab99ef5f001a2b12d0410976fb15ad1610e) · [session](sessions/20261224T050912-7a424306.json) · [verification record](sessions/20261224T050912-7a424306.md) · [measure comparison](docs/rep004-correspondence.md)

Lean 4.33.1 passed 2,156 build jobs. The dependency walk checked 63,074 roots and visited 69,358 declarations. Only propext, Classical.choice and Quot.sound appeared. All 9,223 audit reports matched with multiplicity (9,221 distinct names). Kernel replay matched all 2,154 source modules exactly once. Stage durations were 2.323, 38.791, 331.862 and 367.115 seconds.

The first run stopped during replay. Recovery integrated 24 modules, 115 additional theorem queries and three diagnostics on unchanged scientific inputs. The restoring census now retains the original target bits separately. A single finite controller emits the whole compact word at its first halt and preserves any suffix. The exact clock includes command generation. The 3130B³ and 3130N³ bounds count simultaneous pulses for B = k+p+q+m and N bare bits. The literal writer and reverse reader retain their own assumptions. Catalogue status stays partial.

## Physical radix driver

24 December 2026 · REP-004 · Block 1858 · [cb591ece](https://github.com/david-arruga/atl-lean-formalization/commit/cb591ece98d1ff2b071ede7fa3da6ada861eac2a) · [Session](sessions/20261224T030734-07cb3daf.json) · [Resources](sessions/20261224T030734-07cb3daf.md) · [Technical note](docs/radix-driver.md)

Lean 4.33.1 passed 2,132 build jobs. The dependency walk checked 62,500 roots and visited 68,784 declarations. Only propext, Classical.choice and Quot.sound appeared. All 9,108 audit reports matched with multiplicity. Kernel replay matched all 2,130 source modules exactly once. Stage durations were 4.843, 44.244, 392.535 and 467.776 seconds. The candidate includes 25 modules, 149 public theorem queries and six diagnostics. Five modules and two diagnostics were recovered from bc6e786f. The new controller reads bare bits and preserves the suffix through dictionary emission. The joined check covers nine games, including a noninitial start and action-dependent destinations. Decoder agreement is conditional on the preamble. REP-004 remains partial.

## Radix extraction

24 December 2026 · REP-004 · Block 1857 · [b208f76f](https://github.com/david-arruga/atl-lean-formalization/commit/b208f76f8a26ab8299fb2b756e72cc2ffcdff190) · [session](sessions/20261224T020656-b8eaaecb.json) · [Technical note](docs/radix-extraction.md)

Lean 4.33.1 passed 2,107 build jobs, 60,992 dependency roots, 67,276 visited declarations, 8,959 matching audit reports and an exact replay of all 2,105 modules. Only propext, Classical.choice and Quot.sound appeared. Four stage durations in seconds were 3.947, 53.583, 406.648 and 516.298. Input fingerprint `4190356e3d12099b478a370483f78a0dfb3b963fea27f8a47830b543fe059ee7`. The [resource notes](sessions/20261224T020656-b8eaaecb.md) distinguish cold setup from final verification. The earlier query-only pass preceded Seek and Labels.

Source.extract_eq connects the raw game to a functional command stream. Select.request, Seek.physical and Labels.physical give exact first halts for single requests, shared selection and row entry. The 48-game directory test and two 30-game physical tests passed. Inline repetition remains outside this snapshot. No structural bound changed.

## Direct proposal generation

23 December 2026 · REP-004 · Block 1856 · [f6921222](https://github.com/david-arruga/atl-lean-formalization/commit/f69212224b11a124c106cbf43f2af84411ddfb83) · [Session evidence](sessions/20261223T230127-c058119d.json) · [Technical note](docs/direct-generation.md)

The recovered six files and the ordered-block and physical proofs add 31 modules and 156 public theorem queries. The compact translation preserves the suffix. Prepared and radix commands agree on the row bits, with an exact time difference. Original game decoding into these commands remains open.

Lean 4.33.1 completed 2,099 build jobs. The dependency walk checked 60,520 roots and visited 66,800 declarations. Only propext, Classical.choice and Quot.sound appeared. All 8,890 audit reports matched, including multiplicities. Kernel replay matched all 2,097 source modules. The four stages took 0.567, 68.010, 455.980 and 412.463 seconds respectively.

All six diagnostics were compiled and replayed individually or in focused groups. An initial search-path error for the first diagnostic was corrected before replay. The 26 recovery games, 64 radix triples, boundary registers, prepared rows, setup calls and radix rows passed. Extended tests covered all 27 ternary three-player patterns. The previous five-player recovery test passed on 81 games in 67.284 seconds. Separate runs of both row controls on 51 five-player rows also checked the clock difference in 30.722 seconds.

[Isolated source follow-up](https://github.com/david-arruga/atl-lean-formalization/commit/597fe84ff6f3e0446ee42e9a3677935fdf053887) builds on the verified inputs in a separate checkout. It links a functional extractor on promised source words to the dictionary machine. Two modules and a 48-game diagnostic passed focused checks and replay. It is not included in the global counts above. [Additional isolated diagnostics](https://github.com/david-arruga/atl-lean-formalization/tree/19dbc92af91140f2ee23bce19a5c66d9d2a5b0f8/checks/extended/REP004) passed 243 five-player cases in 152.540 seconds, checked physical tape cells and first halt for 27 rows in 81.722 seconds and repeated that tape check on complete dictionaries for 15 two-state games in 273.205 seconds.

[Resource observations](docs/direct-generation.md#verification-environment) distinguish measured process data from the earlier unexplained exit 137.

## Minimum words and first halts

23 December 2026 · REP-004 · [Technical note](docs/minimum-and-readout.md) · [Session evidence](sessions/20261223T205233-4caedbd1.json)

| Block | Checked claim |
|---|---|
| 1847 | [Twelve-file recovery](https://github.com/david-arruga/atl-lean-formalization/commit/0cdb955bc039187f5e69c05fdb0f04061bc38166). Exact rekeying, support lower bound and matching certificate. All 8,613 audit requests and 2,040 modules passed. |
| 1848 | [Normalized start menus](ATL/Encoding/ArrivalCommonNormalized.lean) yield both matching directions after renaming. The minimum prefix and transducer obstruction keep the atom inequality explicit. |
| 1849 | [Ordinary destination](ATL/Encoding/ArrivalCommonRoundTrip.lean). The least possible head travel with prior knowledge is attained. |
| 1850 | [Delayed marker readout](ATL/Encoding/ArrivalCommonMarkerPipeline.lean). The finite machine saves exactly three ticks and preserves the global bisimulation. |
| 1851 | [Online readers](ATL/Encoding/ArrivalCommonOnline.lean). Improving a word forces a penalty on every strict extension under prefix causality. |
| 1852 | [Bit balance](ATL/Encoding/ArrivalCommonSavings.lean) and [time ratio](ATL/Encoding/ArrivalCommonStageRatio.lean). A factor linear in the number of players is both sufficient and necessary in the worst case after Gate. |
| 1853 | [Plain materialization](ATL/Encoding/ArrivalCommonMaterialization.lean). Renaming cannot bypass the intermediate minimum. Gate realizes a local trace and must pay the stack travel cost. |
| 1854 | [Exact scanner and writer charges](ATL/Encoding/ArrivalCommonLedger.lean) include the unsuccessful search, menu restoration, row transfer and final reversal. |
| 1855 | [Physical order penalty](ATL/Encoding/ArrivalCommonOrderHalt.lean). Both early and late singleton rows project to RowPass, with equal lengths and an exact first-halt difference. |

The intermediate audit matched 8,676 requests but its replay exited 137 after 1,565 modules. A concurrent exploratory build in a separate directory used an existing module name and was killed. The experiment now uses ArrivalCommonPermute. The tracked ArrivalCommonOrder module is unchanged. The cause of the kill is unconfirmed. Full verification was repeated without competing compilations.

[Final Lean revision](https://github.com/david-arruga/atl-lean-formalization/commit/a31e7899884a0923c23c0d2bfd977409d5c363cb) · Lean 4.33.1 · 2,068 build jobs, 59,404 roots, 65,679 declarations visited, 8,734 matching reports and 2,066 modules replayed. Only propext, Classical.choice and Quot.sound appeared. Build, dependency walk, audit and replay took 0.919, 56.423, 401.729 and 229.234 seconds. The session monitor records the output digests.

Each diagnostic was also compiled and replayed separately. Times in seconds follow the order Minimum, Support, Normalized, Marker, Savings, Order. Lean took 0.811, 3.405, 0.646, 12.916, 9.535 and 2.165. Kernel replay took 0.955, 0.903, 0.732, 0.777, 0.759 and 0.752. Larger Marker and Order ranges passed in 601.771 and 143.813 seconds respectively. The [reproduction instructions](docs/minimum-and-readout.md#reproduction) distinguish the extended trials from the checked-in defaults.

### Direct generation candidate

At the end of block 1855 the initial 1856 candidate was separate from main. [e3798784](https://github.com/david-arruga/atl-lean-formalization/commit/e3798784bce59cb5d0d86e94b9840da3585d45d2) on `recovery/rep004-1856-4caedbd1` contains six files relative to the checked source commit. The input action is fixed before enumeration. The output preserves profile order, code and suffix. The number of full profiles sent to the address function equals compact stored memberships. This measure is independent of the physical clock. The three modules add 17 audit queries.

| Isolated check | Seconds | Result |
|---|---:|---|
| Lake | 2.325 | 2,071 jobs passed |
| Dependency scan | 58.808 | 59,463 roots, 65,738 declarations and the same three dependencies |
| Audit | 456.251 | 8,751 reports matched |
| Global replay | 117.617 | Interrupted with exit 137 after 605 module announcements |
| Diagnostic | 1.559 | 26 games passed |
| Individual replays | 1.040, 1.956, 0.859, 0.743 | Restricted, RestrictedWriter, RestrictedCost and the diagnostic passed |

The 2,065 pre-existing module objects under ATL matched the checked build byte for byte. This comparison excludes the changed root module. The exit cause is unconfirmed. The earlier successful run covered 1855 only. The integrated verification above supersedes this isolated attempt.

## Physical common-row translation

23 December 2026 · REP-004 · Blocks 1841–1846 · [Technical note](docs/physical-compaction.md) · [Session evidence](sessions/20261223T195043-25675dd0.json)

The classical ATL semantics and catalogue inventory are unchanged. The result concerns a valid pointed game encoded without a formula. It produces a self-contained compact ATS code and relates the two starts by an alternating bisimulation covering both carriers. The clock stops at this word. It excludes decoding and extensional materialization.

| Block | Checked claim |
|---|---|
| 1841 | [Prepared rows](ATL/Encoding/ArrivalCommonPhysical.lean) project the first physical halt to the row and dictionary passes. The [clock](ATL/Encoding/ArrivalCommonLinear.lean) charges at most 20 times the row payload length plus 24 ticks per row and two final ticks. |
| 1842 | [The full writer](ATL/Encoding/ArrivalCommonHalt.lean) reads all counts and references, restores the row order and leaves the suffix untouched. |
| 1843 | [The shared tape](ATL/Encoding/ArrivalCommonTranslation.lean) carries the intermediate word across one dispatch. The first halt costs at most 1312N³. [One-player games](ATL/Encoding/ArrivalCommonStress.lean) attain cubic order for this schedule. |
| 1844 | [Finite local control](ATL/Encoding/ArrivalCommonTable.lean) covers every control and observation. [Ordinary readout](ATL/Encoding/ArrivalCommonOrdinary.lean) costs 2L + 3 additional ticks and returns the head to zero. |
| 1845 | [The extended table](ATL/Encoding/ArrivalCommonOutputTable.lean) includes the readout. [The ordinary run](ATL/Encoding/ArrivalCommonEndToEnd.lean) costs at most 1379N³. The post-Gate clock lies between 2D and 76D for D intermediate bits. Its worst-case order is N²·indexWidth(N). |
| 1846 | [The canonical bit floor](ATL/Encoding/ArrivalCommonFloor.lean) gives m·indexWidth(q+m) bits. Even one player, one atom and one state suffice to exceed any given multiple of q²m at arbitrarily large input lengths. |

The distinction between counting explicit memberships and storing references remains essential for [LMO08](docs/physical-compaction.md#limits-of-the-comparison). REP-004 stays partial.

### Checks on main

Lean 4.33.1 and Lake used the pinned toolchain and a private copy of the build cache. At [fa1e0283](https://github.com/david-arruga/atl-lean-formalization/commit/fa1e0283e98cdc73c07e0de7f8556e8362049aff) verification stopped during the audit after successful build and dependency stages of 4.875 s and 74.155 s. No audit result or replay was inferred. The next two full runs used separate source fingerprints.

| Source | Lake build | Dependency walk | Full Audit.lean | Public ATL replay |
|---|---:|---:|---:|---:|
| [45ae203b](https://github.com/david-arruga/atl-lean-formalization/commit/45ae203bb79a6cc5d9d23b0678bf5a6326214a7a) | 2,027 jobs in 4.013 s | 58,567 roots, 64,837 visited in 56.690 s | 8,553 reports in 537.688 s | 2,025 modules in 262.190 s |
| [22e54e02](https://github.com/david-arruga/atl-lean-formalization/commit/22e54e02a563856841314c7846e4b1848198acfa) | 2,034 jobs in 3.017 s | 58,705 roots, 64,975 visited in 68.364 s | 8,584 reports in 555.522 s | 2,032 modules in 262.767 s |

The final audit covers 8,582 distinct names and preserves duplicate requests. Both walks and both audits reported only `propext`, `Classical.choice` and `Quot.sound`. All six diagnostics below exited successfully on the later revision. Durations are elapsed command times. Some checks overlapped.

| Command after `lake env lean` | Time | Compile again | Replay | Coverage |
|---|---:|---:|---:|---|
| [checks/ArrivalCommonPass.lean](checks/ArrivalCommonPass.lean) | 12.733 s | 17.405 s | 1.020 s | Row and dictionary reference contracts |
| [checks/ArrivalCommon.lean](checks/ArrivalCommon.lean) | 25.696 s | 30.264 s | 1.011 s | Compact round trips and counting |
| [checks/ArrivalCommonPhysical.lean](checks/ArrivalCommonPhysical.lean) | 0.863 s | 1.338 s | 2.394 s | Six prepared cases including empty and unequal proposals |
| [checks/ArrivalCommonOrdinary.lean](checks/ArrivalCommonOrdinary.lean) | 2.573 s | 3.666 s | 2.570 s | 511 words and six composed readouts |
| [checks/ArrivalCommonEndToEnd.lean](checks/ArrivalCommonEndToEnd.lean) | 4.330 s | 6.409 s | 1.109 s | Four exact clock tuples and 20 stage bounds |
| [checks/ArrivalCommonTranslation.lean](checks/ArrivalCommonTranslation.lean) | 140.493 s | 135.056 s | 0.907 s | 19 complete tape trials and 4,096 suffix trials |

The last two timing columns come from a second pass producing private `.olean` files and replaying each diagnostic module with `leanchecker -v`. All six passed. The published examples use the four tuples in ArrivalCommonEndToEnd. A separate exploratory evaluation with larger parameters was stopped without a result.

### Separate candidate for block 1847

The branch `recovery/rep004-1847-25675dd0` contains [78eab012](https://github.com/david-arruga/atl-lean-formalization/commit/78eab0122d20011191298ed6979d01214a297058) for the minimum under exact expansion and [82fb3e4f](https://github.com/david-arruga/atl-lean-formalization/commit/82fb3e4f69139b2e6e5ad25c0c4e9b8c35d59396) for renamings and extensional menu equality at start copies. Its parent on main is [22e54e02](https://github.com/david-arruga/atl-lean-formalization/commit/22e54e02a563856841314c7846e4b1848198acfa). The [diagnostic on keys](https://github.com/david-arruga/atl-lean-formalization/blob/82fb3e4f69139b2e6e5ad25c0c4e9b8c35d59396/checks/ArrivalCommonMinimum.lean) checks 196 combinations of inline slots and common payloads, plus five padded dictionaries. The [menu diagnostic](https://github.com/david-arruga/atl-lean-formalization/blob/82fb3e4f69139b2e6e5ad25c0c4e9b8c35d59396/checks/ArrivalCommonSupport.lean) constructs redundant presentations and tests 16 games.

The key diagnostic compiled in 0.970 s and replayed in 0.902 s. The menu diagnostic compiled in 3.958 s and replayed in 0.877 s. The candidate built 2,042 jobs in 2.006 s with incremental reuse. The eight modules replayed separately in 1.224, 0.969, 0.971, 0.617, 0.667, 0.923, 0.822 and 0.669 s in the order listed in the [handoff](ESTADO.md#handoff-for-the-next-session). The query subset returned 8,613 of 8,613 reports in 2.686 s. The separate dependency walk covered 58,821 roots and 65,091 declarations in 86.649 s. No unexpected axiom occurred. These are development checks outside the main session fingerprint. The candidate still needs the complete audit with regressions and global replay after integration. See the [handoff](ESTADO.md#next-block).

## Common-row pass boundary

23 December 2026 · REP-004 · 1840

[RowPass](ATL/Encoding/ArrivalCommonPass.lean) consumes exactly one ordinary
dictionary row, returns an arbitrary suffix and prepends the exact compact
row to an arbitrary output prefix. Its list composition reads the actual
concatenation and exposes the reversed stack order instead of silently
appending. The no-singleton theorem emits an empty
common list and copies every slot unchanged. The executable regression
checks all 4,096 two-player menu masks and transition tables used by the
common-row family, plus explicit selected-singleton and no-singleton branches. This checkpoint deliberately
makes no physical-time claim: the finite tape control and the charge for every
rewind and copy remain the next REP-004 step.

Lean 4.33.1 completed the 2,001-job build. The new source module and focused
diagnostic replayed with `leanchecker`. The ten new proof declarations report
only `propext`, `Classical.choice` and `Quot.sound`; no project axiom was added.
The complete updated `Audit.lean` run finished with all 8,422 requested reports
over 8,420 distinct names and the same three standard axioms. A subsequent
verbose `leanchecker` replay of the complete public `ATL` import also finished
successfully, including the new row-pass module. The final independent
dependency walk visited 63,621 declarations from 57,366 roots and again found
only `Quot.sound`, `Classical.choice` and `propext`.

## Stable quotients and scheduled witness size

23 December 2026 · 1838–1839

[Stable quotients](docs/quotient-models.md) inherit the selected representative's state-dependent action types and project successors to blocks. The projection is an alternating bisimulation for every coalition. Truth is independent of both the original state inside a block and the representative. The result is more general than the finite candidate because no finiteness hypothesis is used. It assumes the partition is stable and makes no minimisation claim.

[The scheduled count](docs/scheduled-size.md) exposes the survivor sublist bound, handles the inert clock when the agenda is empty and proves the `4L · 2^(8L)` carrier bound for the actual satisfying state of every accepted input. It does not price actions, transitions, an encoded table or construction time.

Lean 4.33.1 completed the full 2,000-job build. The two focused diagnostics compiled. The quotient diagnostic puts `Bool` actions at one state and `Unit` actions at another state in the same stable block. The scheduled diagnostic checks an accepted atomic formula with an empty agenda. `leanchecker` replayed both new modules. The focused checkpoint queried all twelve new public proof declarations and found only `propext`, `Classical.choice` and `Quot.sound`; the projection theorem itself is axiom-free. The warnings came from unchanged imported files. The complete historical Audit run was interrupted after several minutes, so no complete 8,412-report count is claimed for this checkpoint.

## Local references and finite premises

23 December 2026 · 1836–1837 · [177f0277](https://github.com/david-arruga/atl-lean-formalization/commit/177f02773dd557d63b086485b059822be3a07b46)

The three updates between ad3e7a45 and the starting tip 93d608ea changed only documentation. [Local references](docs/arrival-wire.md#sharing-singleton-proposals) preserve the whole dictionary. The tight size bound for this binary format does not supply a machine clock. [The second result](docs/coverage-review-5.md#limits-of-completeness-for-sets-of-premises) separates finite satisfiability of each fragment from joint satisfiability. No theorem about an infinitary derivation system is assumed.

Lean 4.33.1 built 1,998 jobs. The 13 linter warnings were in unchanged files. The 59 new theorem names were checked via the public import. [Arrival checks](checks/ArrivalCommon.lean) cover 16 menu masks times 256 tables, ten diagonal cases and seven mixed families. [Premise checks](checks/Noncompactness.lean) evaluate the eventuality and all delays through d+1 at every state for d from 0 to 16. The empty fragment and a nonconsecutive fragment with a repeated depth are included. The verbose replay matched all 1,996 project modules exactly. The 62 replayed diagnostics comprise the arrival, listed projection, signature boundary, noncompactness, coalition, determined simulation and comparison stack tests with their dependencies.

[Direct paths](https://github.com/david-arruga/atl-lean-formalization/blob/53848aae63ad3f7440d6db367a3ac49d02db0edd/checks/NoncompactnessTables.lean) check all tables, valuations and starts for a single two-action player and one atom through q = 3 states. The count is 2 + 128 + 17,496 = 17,626. For each pointed game, action words of length q−1 determine whether every path sees p by that deadline and which depths below q always avoid p. The executable finite checker agreed on all cases. To run this check after building the library, compile its import first.

```sh
mkdir -p .lake/build/lib/lean/checks
lake env lean -o .lake/build/lib/lean/checks/Noncompactness.olean checks/Noncompactness.lean
lake env lean -o .lake/build/lib/lean/checks/NoncompactnessTables.olean checks/NoncompactnessTables.lean
lake env leanchecker -v checks.NoncompactnessTables
```

Both complete runs of Audit.lean and a separate extraction matched the 8,400 requested axiom reports, with 8,398 distinct names. StateCount.load and StateCount.first_three already had repeated queries. Three kernel walks visited 63,541 declarations from 57,286 roots. A separate walk starting only from the 59 new theorems visited 7,819 declarations. Only propext, Classical.choice and Quot.sound were found. Fresh replay also passed on a temporary import of the two new endpoints with the 59 axiom queries.

The independent clean build started from [beff8f7f](https://github.com/david-arruga/atl-lean-formalization/commit/beff8f7fbfa7f8b0375b070d723f5c856d31e8bc). Its public sources, import root and audit driver match 53848aae. The last separately compiled small-game diagnostic was added at 53848aae. All three new diagnostics passed against the clean library. Verbose fresh replay succeeded on ATL alone and on an aggregate import of ATL, the nine examples and all 62 diagnostics. The earlier interrupted replay at the 1835 checkpoint concerned an older tree.

A [size comparison](docs/arrival-wire.md#comparing-the-stored-words) gives three reproducible examples. In an additional temporary test, every strict prefix of each of the first five diagonal and five mixed-family outputs failed to parse. Five suffixes per word were returned unchanged.

**Limit of the extra measurements.** Two optional evaluator batches requesting full binary outputs through 64 players were interrupted before they returned. The published word lengths above use the separately completed small run. Applying [Common.diagonal](ATL/Encoding/ArrivalCommonComparison.lean#L25) at 62 in Lean confirms a 326-bit input with 64 players, 63 local references, 128 compact memberships, 4,096 ordinary dictionary memberships and 266,240 literal memberships. This specialization does not time the writer. [Common.family_counts](ATL/Encoding/ArrivalCommonSharp.lean#L53) at 12 also confirms 53,248 stored memberships with one local reference and 4,097 arrival states.

**Inventory reconciliation.** The [fixed-cap classification](docs/coalition-refinement.md#scope-of-the-fixed-cap-result), legal reduction and separating examples settle the classical ATL comparison specified in EQ-006. The fixed coalition and complement are kept distinct. The catalogue now has 118 IDs, with 5 definitions, 92 proved, 5 partial and 16 open. REP-004 remains partial. The premise example supplies a scope boundary for DED-016.

## Concrete comparison machines

23 December 2026 · EQ-006 · 1833–1835 · [ad3e7a45](https://github.com/david-arruga/atl-lean-formalization/commit/ad3e7a453415a2c6a5df6b174bfa34032c2d0662)

[The machine](ATL/Encoding/RelationStackTape.lean) reads all binary inputs. For n bits and d sweeps its exact first halt costs d(2n+d+1) transitions. Both modes share a polynomial deadline at fixed cap. [The lower bound](ATL/Encoding/RelationStackTapeLower.lean) concerns only these machines. [The common reduction](ATL/Encoding/RelationStackReduction.lean) maps negative as well as positive inputs to legal pairs. The 16 boundary trials used every mask on two players and both modes at caps one and two.

Both builds reached 1,990 jobs. Replaying 1,984 modules and the four additions covered the full module set. Audit.lean through 1832 and its 19 appended queries matched the 8,341 reports checked together. The independent walks agreed on 57,046 roots and 63,298 declarations with only standard axioms. An extra fresh replay was interrupted by disconnection.

## Fixed cap comparison on arbitrary words

23 December 2026 · EQ-006 · 1824–1832 · [4aea4300](https://github.com/david-arruga/atl-lean-formalization/commit/4aea4300c38d59b1b3517a51973c097dfe078162)

For each fixed player cap both word languages belong to P. They are P-complete exactly for positive caps. The independent replay and source review for the catalogue are in progress. The two builds reached 1,986 jobs with 13 prior warnings. Cumulative kernel replay matched all 1,984 modules. Twenty test modules compiled and replayed. The 8,322 extracted reports and a separate walk of 57,018 roots and 63,270 declarations found only propext, Classical.choice and Quot.sound. Tests included each strict truncation of two valid encodings, both possible trailing bits, cap zero, empty and ambiguous proposals and all four combinations of model validity. Sixteen controller runs from raw words matched the functional decision.

## Comparison from label streams

23 December 2026 · EQ-006 · 1816–1823 · [b6853d58](https://github.com/david-arruga/atl-lean-formalization/commit/b6853d58749a864c7bdc4fdae2c243a59fe2e9cb)

The 43-lane finite controller starts from labels, binary fields, rows and the reversed mask. Validation and unpacking remain outside this suffix. Lean 4.33.1 built 1,973 jobs with 13 prior warnings. The baseline and incremental replays covered all 1,971 modules. All 8,280 extracted queries passed. The independent walk inspected 56,729 roots and 62,981 declarations with only propext, Classical.choice and Quot.sound. Focused checks covered 48 two-player trials, all eight masks on a three-player witness, 60 conversion cases, unequal widths, empty fields and all 237 seed controls. First-halt tests compare both modes and both membership values.

## Comparison from the indexed output

23 December 2026 · EQ-006 · 1812–1815 · [0394a5ca](https://github.com/david-arruga/atl-lean-formalization/commit/0394a5ca136035271af8943d8f770e20afdc4389)

The 23-lane controller now starts at the indexed output. Its clock is polynomial at each fixed player cap. Producing the indexed output from arbitrary raw words remains open. Lean 4.33.1 built 1,962 jobs with 13 prior warnings. All four new modules and three focused test files replayed. The 8,234 extracted queries and the independent walk of 56,493 roots and 62,745 declarations found only propext, Classical.choice and Quot.sound. All six previously outstanding round examples now pass with materialized snapshots. Additional runs checked 50 table pairs and modes, all 16,129 pairs of binary streams up to length six and 256 dimension pairs from 0 to 15. All 207 simulation and 281 bisimulation controls and all 23 lanes round-trip. Four runs from indexed data check the first answer against limited on a pair with different verdicts.

## Comparison from prepared tables

23 December 2026 · EQ-006 · 1806–1811 · [556eafe0](https://github.com/david-arruga/atl-lean-formalization/commit/556eafe0c184d000cc2d377ec2321637a6ecb44b)

The 23-lane controller decides the comparison from prepared menus, seed bits, the round count and the two query headers. Both modes have a proved first answer and an exact sweep count. EQ-006 remains partial on raw input. Lean 4.33.1 completed 1,958 jobs with 13 pre-existing warnings. The combined replay matches all 1,956 tracked modules exactly, using the separate 1,950-module replay through 1805 and the six new module replays. The 8,213 extracted queries include one report for each of the 150 theorems added since 1786. The independent kernel walk covered 56,384 roots and 62,636 declarations. Both checks found only propext, Classical.choice and Quot.sound. All 14 focused regression files compiled and replayed through 1805. For each of the 1,023 words of length zero through nine, both the direct evaluator and the reversed loader passed bit, first-time and previous-observation checks. Full Audit.lean finished through 1805 with 8,181 reports. Its only changes since then are the 32 additional dependency queries covered by the final extracted run.

Two additional direct execution trials for the complete round were stopped before they reported a result. They are excluded from the regression count. The proofs of round_run, iter_run and prepared_first passed kernel replay. For a future execution check, isolate the empty-table guard first and measure its elaboration and evaluation times separately.

## Loading and writing comparison cells

23 December 2026 · EQ-006 · 1798–1805 · [55bcf4c6](https://github.com/david-arruga/atl-lean-formalization/commit/55bcf4c648f5b384d71c20258bff43b448243d79)

On any reversed m-bit program the one-tape loader and evaluator halt within 100(m+2)² ticks. The twenty-lane writer emits a full comparison cell and advances its column. The loop and the raw input generator remain open. Both builds completed 1,952 jobs with the same 13 warnings. All eight new modules and four focused checks replayed. The 8,181 extracted queries and the independent walk of 56,263 roots and 62,514 declarations found only propext, Classical.choice and Quot.sound. The previous checkpoint passed the full audit and all 1,942 module replays. The separate replay later covered all 1,950 modules and the full audit matched all 8,181 reports.

## Routed stacks and postfix evaluation

23 December 2026 · EQ-006 · 1793–1797 · [85a14605](https://github.com/david-arruga/atl-lean-formalization/commit/85a14605810d13c2f5a2729aef35258611b6d9a4)

The one-tape postfix evaluator halts within 64(m+2)² ticks on every m-bit program. Its bit agrees with Related on generated code for legal comparisons. Generation from raw pair input remains open. The build completed 1,944 jobs with 13 prior warnings. All seven new modules and four focused check files passed kernel replay. The 8,132 extracted queries and the independent walk of 56,006 roots and 62,256 declarations found only propext, Classical.choice and Quot.sound. The previous checkpoint also passed full Audit.lean with 8,097 queries and a combined replay of 1,935 modules. Tests include 3,600 paired stack operations and a counterexample to unaligned input.

## Comparison hardness and finite sweeps

23 December 2026 · EQ-006 · 1787–1792 · [9b74b7a7](https://github.com/david-arruga/atl-lean-formalization/commit/9b74b7a7708c79d2da9a1662f67c6901d1201075)

The [lower bound](ATL/Encoding/RelationChoiceLower.lean) is unconditional at every positive player cap. The [first-halt transfer](ATL/Complexity/DoubleSweepTime.lean) applies to finite sweep programs. The pipeline instance remains open. Lean 4.33.1 completed 1,937 jobs with 13 prior warnings. The resumed clean baseline replay and seven new replays match exactly 1,935 module names. Both check files compiled and replayed. All 8,097 extracted queries passed. The independent kernel walk covered 55,727 roots and 61,974 declarations with only propext, Classical.choice and Quot.sound. An additional run of [trial](checks/DoubleSweepTime.lean) checked all 8,191 binary words through length 12 with each of three starting controls, including immediate halt. The sample checks examine the head, tape, earlier observations and final bit.

## Left table and right frame

23 December 2026 · EQ-006 · 1780–1786 · [1b5fba45](https://github.com/david-arruga/atl-lean-formalization/commit/1b5fba45ee0e22a7098ec6388ed66e722e67730c)

ChallengeTags.prefix_space reaches the end of the left table. SecondTable.frame_run emits the separator, unary vertex count and right start index from the restored bank. Composition with the second table remains open. Lean 4.33.1 completed 1,930 incremental jobs with 13 existing warnings. The baseline kernel replay and seven new replays together match all 1,928 module names. The root gained imports only. All seven new check files and 19 related prior checks compiled and replayed. The 8,063 extracted axiom queries and the independent walk of 55,550 roots and 61,797 declarations found only propext, Classical.choice and Quot.sound. The complete Audit.lean ran on the baseline. The clean rebuild was interrupted before completion. No claim of full writer correctness or unconditional hardness is made.

## Initial sweep and positive claims

22 December 2026 · EQ-006 · 1778–1779 · [982f3f28](https://github.com/david-arruga/atl-lean-formalization/commit/982f3f28995ad5c17ce8160e1580002dd0e65db3)

The seven-register prefix covers all initial claim tags. Positive-time claims have a checked schedule and pin addresses. Their physical writer remains open. The [sweep checks](checks/RelationChoiceSeedScan.lean) compare the complete intervals at horizons zero and one and the first positive pair. The [positive checks](checks/RelationChoicePositiveTags.lean) cover the empty range, a full positive interval, both pin sides and a stationary machine with successful and failed proposals at horizons one and two. Both new check files passed elaboration and kernel replay.

Lean 4.33.1 completed 1,923 jobs with the same 13 warnings. The baseline replay of 1,919 modules at aa86b7d3 and the two separate new module replays cover exactly the 1,921 tracked ATL module names. The root gained only imports. All 8,030 extracted axiom queries passed. The independent kernel walk covered 55,422 roots and 61,665 declarations. Both checks found only propext, Classical.choice and Quot.sound. EQ-006 remains partial.

## Time-zero claim tags

22 December 2026 · EQ-006 · 1777 · [842e8b8e](https://github.com/david-arruga/atl-lean-formalization/commit/842e8b8ed56d78d2cae9089fbc8c3135acc0edfe)

At any time-zero pair, SeedTags.run emits all claim tags at that address from a single input inspection. The complete prefix still ends after the terminal tags. The [seed checks](checks/RelationChoiceSeedTags.lean) cover initial and final addresses, empty and nonempty inputs, both pin sides and the first and last choices for all six proposed cells of the sample machine.

Lean 4.33.1 completed 1,921 build jobs with 13 unchanged warnings. The 1,918 modules replayed at [b5472bbb](https://github.com/david-arruga/atl-lean-formalization/commit/b5472bbbac764963dc2feb65559f284aa6e6c27d) and the separately replayed seed module match all 1,919 tracked ATL module names. The root gained only an import. All 8,009 extracted axiom queries passed. The independent kernel dependency walk covered 55,363 roots and 61,606 declarations. Both checks found only propext, Classical.choice and Quot.sound. All 13 RelationChoice check files passed elaboration and replay across the two revisions. The full log-space writer and the bridge to Complexity.InP remain open.

## Terminal tags

22 December 2026 · EQ-006 · 1776 · [b5472bbb](https://github.com/david-arruga/atl-lean-formalization/commit/b5472bbbac764963dc2feb65559f284aa6e6c27d)

The seven-register transducer emits the two terminal tag triples in the left table and stops at the first claim tag. Each indexed question selects its own right pin. [Independent bit checks](checks/RelationChoiceTerminalTags.lean) cover both triples at horizons zero and one. The build completed 1,920 jobs. The 8,003 extracted queries passed. The independent walk visited 61,575 declarations from 55,332 roots with only the three standard dependencies.

## State rows and root tags

21 December 2026 · EQ-006 · 1757–1775 · [c4887c1b](https://github.com/david-arruga/atl-lean-formalization/commit/c4887c1b728c77a6024c7e6553db15382995fb56)

The terminal rows ([3ddac877](https://github.com/david-arruga/atl-lean-formalization/commit/3ddac877c5e9e29e28941eecd117f345d0e100ad)) and the claim and challenge rows ([e56bbb34](https://github.com/david-arruga/atl-lean-formalization/commit/e56bbb34d1ad2d376eaab89689a0d46b13bb7564)) reach the first tag. One-hot bands and both pin destinations ([464baf47](https://github.com/david-arruga/atl-lean-formalization/commit/464baf479fbab09e8c46cec5289402b9e2af58f9)) feed the first address group ([934b7149](https://github.com/david-arruga/atl-lean-formalization/commit/934b71491b100d79efc0029a63dfd87e0d0b2e62)). The final five modules save and restore the outer address, run both variable loops and prove RootTags.prefix_space.

Lean 4.33.1 completed 1,919 build jobs. The 13 existing warnings came from unchanged modules. StateCount.load and PairLimit.check retain their original statements. The kernel replay covered all 1,912 ATL modules at [934b7149](https://github.com/david-arruga/atl-lean-formalization/commit/934b71491b100d79efc0029a63dfd87e0d0b2e62) and all five additions separately. The final combined replay matched all 1,917 tracked ATL modules exactly. All 7,992 extracted axiom queries passed at the final source revision, including 208 added since 765429f2. Four additional checks on Growth.const, add, mul and raise passed. The independent dependency walk reported 55,290 roots and 61,533 visited declarations. Only propext, Classical.choice and Quot.sound appeared. All 15 focused checks passed elaboration and replay. [State schedules](checks/RelationChoiceState.lean) include the empty challenge range. [Pins](checks/RelationChoicePins.lean), [the first address](checks/RelationChoiceCut.lean) and [the full schedule](checks/RelationChoiceSeven.lean) check both boundaries, interior positions and independently assembled fields for rejecting and accepting controls.

Reproduce with `lake build`, `lake env leanchecker -v ATL`, `lake env lean checks/KernelDependencies.lean` and `lake env lean Audit.lean`. The focused files are checks/RelationChoice*.lean plus SerialComparison, ChallengeRows, ClaimWords and RootEmission under checks/. The complete Audit.lean run passed at 934b7149, including the executable examples and 7,966 queries. The only change to Audit.lean after that revision was an append of 26 queries. They passed separately against c4887c1b and again with the full extracted query list. The executable examples were not rerun with the five new imports.

## Root row writer

21 December 2026 · EQ-006 · 1744–1756 · [02153f97](https://github.com/david-arruga/atl-lean-formalization/commit/02153f972518b26fcabab9fc49d25d112cffb359)

The [headers](https://github.com/david-arruga/atl-lean-formalization/commit/cafe1fb222d814281c52d0e332ff115f07ad194f) restored bank five. The [stream](https://github.com/david-arruga/atl-lean-formalization/commit/80121e532fdd6e9559c09841777e3da07a3ab739) passed a 1,895-job build, replay of all 1,893 ATL modules, six focused regressions and an independent dependency walk (54,308 roots, 60,541 visited). The five subsequent root modules passed focused replay, the 1,900-job build and [manual row comparison](checks/RelationChoiceRoot.lean) for H = 0,1. All 7,872 extracted queries passed. Only propext, Classical.choice and Quot.sound appeared. The subsequent [state and tag checks](#state-rows-and-root-tags) include this revision’s queries.

## Numbered comparison words

21 December 2026 · EQ-006 · 1739–1743 · [35924af2](https://github.com/david-arruga/atl-lean-formalization/commit/35924af2964f4bdd8733342c741119198b4b8d0b)

The source at 94fb2c92 and main at 765429f2 differed only in documentation. Lean 4.33.1 built the five new modules and replayed each with leanchecker. All 22 added audit queries passed with only standard dependencies. [Row tests](checks/RelationChoiceRows.lean) check starts, root choices, terminal pins, loss and branch coordinates, all three universal choices and the centre question at horizons zero and one.

## Claim games for both comparisons

21 December 2026 · EQ-006 · 1732–1738 · [94fb2c92](https://github.com/david-arruga/atl-lean-formalization/commit/94fb2c92b1fcfb91818f9653bc2a0a57dedbc0ef) · [Claim games for both comparisons](docs/coalition-refinement.md#claim-games-for-both-comparisons)

The recovery point was [block 1675](https://github.com/david-arruga/atl-lean-formalization/commit/f1fc88bcad5a147daeef318f4401f7a6dd2e67d4), checked against its Lean anchor b6339325. Work resumed with the first unresolved grouping obligation. The last Lean revision above builds with Lean 4.33.1 in 1,883 jobs with 13 existing warnings outside the changed files. Full kernel replay covered all 1,881 tracked ATL modules exactly once. The 33 selected regressions through block 1737 and the added numbering regression all compiled and replayed. These include [RelationChoice](checks/RelationChoice.lean) and [RelationPipeline](checks/RelationPipeline.lean). [RelationChoiceIndex](checks/RelationChoiceIndex.lean) exhaustively checked the round trip for 15,675 and 83,319 vertices at horizons zero and one and tested the empty root menu separately. The whole Audit.lean file passed at [500b1a11](https://github.com/david-arruga/atl-lean-formalization/commit/500b1a11f4902a05386b526159d1dd0ffafe92ee) with 7,760 queries. The seven added modules passed focused replay. All 7,784 extracted queries passed together against the final library. An independent kernel dependency walk from 54,074 roots visited 60,274 declarations. Both checks reported only propext, Classical.choice and Quot.sound. The whole-file run predates the last 24 queries.

## Physical decision and cap separation

21 December 2026 · EQ-006 · 1721–1731 · [500b1a11](https://github.com/david-arruga/atl-lean-formalization/commit/500b1a11f4902a05386b526159d1dd0ffafe92ee) · [Physical decision and cap separation](docs/coalition-refinement.md#physical-decision-and-cap-separation)

Starting after block 1720, Lean 4.33.1 passed builds of 1,874 and 1,876 jobs, replays of the eleven new modules and 26 plus 10 focused dependency queries with only propext, Classical.choice and Quot.sound. [RelationPipeline](checks/RelationPipeline.lean) compiled and replayed raw inputs separating forward simulation, bisimulation and empty-coalition simulation. It also checked illegal intersections, an exceeded cap, extensions, truncation and the empty word. All 7,760 extracted dependency queries matched. The independent kernel walk at this anchor visited 60,061 declarations from 53,864 roots with the same three axioms. The whole-file audit and full replay were still running at this checkpoint.

## Physical comparison stage

21 December 2026 · EQ-006 · 1713–1720 · [8aeca592](https://github.com/david-arruga/atl-lean-formalization/commit/8aeca592dcafe758baf8077bad77b29dc729430e) · [Physical comparison stage](docs/coalition-refinement.md#physical-comparison-stage)

Lean 4.33.1 passed 1,865 jobs, kernel replay of the eight new modules and 33 focused queries with only propext, Classical.choice and Quot.sound. [RelationSweep](checks/RelationSweep.lean) compiled and replayed all four combinations of 2 by 3 and 3 by 2 with simulation and bisimulation. It checks exact code, the previous output, the last live pulse, both restored tables, empty logs, reset indices and unchanged stride.

## Nested move tests

21 December 2026 · EQ-006 · 1704–1712 · [8e7f9e26](https://github.com/david-arruga/atl-lean-formalization/commit/8e7f9e26c457eab7c70de5e42035cf7d2174de0d) · [Nested move tests](docs/coalition-refinement.md#nested-move-tests)

Lean 4.33.1 passed 1,857 jobs, replay of the nine new modules and 34 focused queries with only propext, Classical.choice and Quot.sound. [RelationNest](checks/RelationNest.lean) compiled and replayed the two physical orientations on a 2 by 5 matrix with nonempty suffixes and an existing output, varying reply counts, repeated destinations, empty menus and empty groups. The final live pulse and exact postfix output were checked.

## Framed matrix reads

21 December 2026 · EQ-006 · 1699–1703 · [2d8e8b93](https://github.com/david-arruga/atl-lean-formalization/commit/2d8e8b931824657b7d10f1ca61cdb2b5e3a9792d) · [Framed matrix reads](docs/coalition-refinement.md#framed-matrix-reads)

Lean 4.33.1 passed 1,848 jobs, replay of all five new modules and 19 focused queries with only propext, Classical.choice and Quot.sound. [RelationFramed](checks/RelationFramed.lean) compiled and replayed every position in 2 by 5, 4 by 3 and singleton matrices in each orientation, checking preserved suffixes, the last live pulse and direct agreement with Expr.read and addr.

## Physical menus from comparison words

21 December 2026 · EQ-006 · 1689–1698 · [84e729cc](https://github.com/david-arruga/atl-lean-formalization/commit/84e729cc164f00ff9eea1a545a0a981c9c5e5d09) · [Physical menus from comparison words](docs/coalition-refinement.md#physical-menus-from-comparison-words)

Lean 4.33.1 passed builds of 1,841 and 1,843 jobs, replay of the ten new modules and 30 plus 6 focused queries with only propext, Classical.choice and Quot.sound. [RelationRows](checks/RelationRows.lean) checked first halt, arbitrary suffixes and semantic groups on changing arities and interleaving. [RelationIndexed](checks/RelationIndexed.lean) checked both menu tapes, preserved starts, seed, masks and rejection on malformed words and lower caps. Both compiled and replayed. A separate rerun of 25 preceding regression modules passed.

## Physical grouping of a row

21 December 2026 · EQ-006 · 1680–1688 · [72470a6f](https://github.com/david-arruga/atl-lean-formalization/commit/72470a6ff3eeb301bd3f329097e246251c0e78c6) · [Physical grouping of a row](docs/coalition-refinement.md#physical-grouping-of-a-row)

Lean 4.33.1 passed 1,833 build jobs, replay of the nine new modules and 41 focused dependency queries with only propext, Classical.choice and Quot.sound. [RelationGather](checks/RelationGather.lean) compiled and replayed the physical and stack executions on interleaved masks, unequal coordinates, repeated destinations, empty inputs and nonempty suffixes, including the last live pulse. The earlier whole-file audit at block 1675 also returned all 7,544 expected names.

## Stable coalition grouping

21 December 2026 · EQ-006 · 1676–1679 · [0467a6a5](https://github.com/david-arruga/atl-lean-formalization/commit/0467a6a5aa0add4b97aa1b43c202c3fde1d940ef) · [Stable coalition grouping](docs/coalition-refinement.md#stable-coalition-grouping)

Recovered from f1fc88bc with Lean sources at b6339325. Two local drafts were rechecked and completed. Lean 4.33.1 passed 1,824 jobs, replay of the four new modules and 17 focused queries with only propext, Classical.choice and Quot.sound. [RelationGrouping](checks/RelationGrouping.lean) compiled and replayed over every mask of the interleaved example and all four masks on twelve two-player games with variable menus. It checks serialization, multiplicity, empty and full coalitions and constant destinations.

## Unary state fields

21 December 2026 · EQ-006 · 1670–1675 · [b6339325](https://github.com/david-arruga/atl-lean-formalization/commit/b6339325e5116a3f192f212b463c72c08c6f2fe0) · [Unary state fields](docs/coalition-refinement.md#unary-state-fields)

Lean 4.33.1 passed 1,820 jobs, six new module replays and 26 focused axiom queries with only propext, Classical.choice and Quot.sound. [RelationNumbers](checks/RelationNumbers.lean) compiled and replayed over 54 stream cases, including empty inputs, reversed order and repeated values across widths. Twenty raw cases check the resulting point and destination tapes, both menus, the program prefix, the mask and rejection.

## Initial matrix from raw input

21 December 2026 · EQ-006 · 1661–1669 · [3ca3206d](https://github.com/david-arruga/atl-lean-formalization/commit/3ca3206dec5936e7a1a58ddcf74b73778523d3ad) · [Initial matrix from raw input](docs/coalition-refinement.md#initial-matrix-from-raw-input)

Lean 4.33.1 passed 1,814 jobs. All nine new library modules replayed, and 39 focused queries showed only propext, Classical.choice and Quot.sound. [RelationInitial](checks/RelationInitial.lean) compiled and replayed over 100 dimension triples, including empty fields and asymmetric rectangles with nonempty earlier output. The 28 raw cases cover both comparison prefixes, a 3 by 2 game with two atoms, dynamic menu products, rejection and preserved side tapes.

## Parallel field preparation

21 December 2026 · EQ-006 · 1654–1660 · [5befa294](https://github.com/david-arruga/atl-lean-formalization/commit/5befa29420c98f74800dffb7fa20160b982a8efc) · [Parallel field preparation](docs/coalition-refinement.md#parallel-field-preparation)

Lean 4.33.1 passed 1,805 jobs and kernel replay of the seven new modules. The 30 focused queries after correcting six namespace references used only propext, Classical.choice and Quot.sound. [RelationPrepare](checks/RelationPrepare.lean) compiled and replayed. It inspects all four field tapes on each side and the reversed mask, including unequal durations in both directions. It also checks missing and trailing bits, excess arity, failed intersections and empty input.

## Separating explicit rows

21 December 2026 · EQ-006 · 1649–1653 · [0ab0af7c](https://github.com/david-arruga/atl-lean-formalization/commit/0ab0af7c39b267336de9289b2631a871dd35f2a4) · [Separating explicit rows](docs/coalition-refinement.md#separating-explicit-rows)

The baseline was cd35a2cb with source 2f362e0d. Lean 4.33.1 passed 1,798 build jobs, kernel replay of the five new modules and 22 focused queries with only propext, Classical.choice and Quot.sound. [RelationStreams](checks/RelationStreams.lean) compiled and replayed. It tests twelve games at three suffixes, with changing menu products, nonzero starting state, two-bit labels and two-bit destinations. Changing the menus leaves labels fixed while changing both other streams. The physical checks inspect the last live and first halted configurations.

## Restoring instruction writers

21 December 2026 · EQ-006 · 1646–1648 · [2f362e0d](https://github.com/david-arruga/atl-lean-formalization/commit/2f362e0d86e1105bd64581791f61d54b1955cee1) · [Restoring instruction writers](docs/coalition-refinement.md#restoring-instruction-writers)

This session started from [10021a9a](https://github.com/david-arruga/atl-lean-formalization/commit/10021a9ae0a738238f34ccbd9490b27d9b61fb1c) after block 1600. Through block 1648 it added 48 library modules, five regression files and 239 axiom queries. Lean 4.33.1 passed 1,793 build jobs with 13 prior warnings. Full kernel replay matched all 1,791 library modules by name, including the root. The full Audit.lean run through [010aabc3](https://github.com/david-arruga/atl-lean-formalization/commit/010aabc35b552ea9892f6d83f7262e107eb6264f) passed with 7,411 queries and its embedded regressions. The final change only appends 16 queries to that file. A separate pass ran all 7,427 queries on the final library and matched every name exactly once. The independent [kernel dependency walk](checks/KernelDependencies.lean) visited 57,400 declarations from 51,212 roots. Both checks saw only propext, Classical.choice and Quot.sound.

Twenty regression modules compiled and replayed across the final two source checkpoints. The first nineteen cover coalition rounds and matrices, boards and words, complementary and determined tests, signature boundaries, serial comparison, matrix refinement, arrival, the five listed projection stages, the reader, physical parsing, validation and the VM. [RelationWriters](checks/RelationWriters.lean) adds 121 addresses over sixteen rectangular shapes and all 85 label pairs at widths zero through three. The tests compare the whole stack result and inspect the physical halt before and after the last tick.

## Synchronous matrix execution

21 December 2026 · EQ-006 · 1634–1645 · [010aabc3](https://github.com/david-arruga/atl-lean-formalization/commit/010aabc35b552ea9892f6d83f7262e107eb6264f) · [Synchronous matrix execution](docs/coalition-refinement.md#synchronous-matrix-execution)

Lean 4.33.1 passed 1,790 jobs with 13 prior warnings. Kernel replay matched all 1,788 modules by name. The independent dependency walk reached 57,204 declarations from 51,021 roots with only propext, Classical.choice and Quot.sound. [RelationVM](checks/RelationVM.lean) compiled and replayed. It compares all 512 table-pair and mode combinations with four rounds of the reference algorithm, tests eight physical first stops and distinguishes one-way matching from back-and-forth matching, rejected words and valid negative answers.

## Validation of both systems

21 December 2026 · EQ-006 · 1623–1633 · [7acf540f](https://github.com/david-arruga/atl-lean-formalization/commit/7acf540f99114a402368aac32e8d0d2877dd6279) · [Validation of both systems](docs/coalition-refinement.md#validation-of-both-systems)

Lean 4.33.1 passed 1,778 jobs. The 1,774 modules at the validation stage replayed, followed by both consumer modules. The 7,348 axiom queries ran separately from the embedded tests in Audit.lean. The independent walk traversed 56,820 declarations from 50,656 roots with only propext, Classical.choice and Quot.sound. [Validation](checks/RelationValidation.lean) compiled and replayed after the two reader tests. It checks all sixteen combinations of singleton, repeated, empty and two-distinct last-row proposals, both modes, unequal body sizes, three players, truncations and a negative comparison. The subsequent [whole-file audit](#restoring-instruction-writers) covers this checkpoint.

## Physical comparison reader

21 December 2026 · EQ-006 · 1616–1622 · [cbb1d7aa](https://github.com/david-arruga/atl-lean-formalization/commit/cbb1d7aa42e3a8bd7911c35a2e0e9876126161bc) · [Physical comparison reader](docs/coalition-refinement.md#physical-comparison-reader)

The complete Audit.lean rerun at c7965e44 passed with all 7,258 queries. This extension passed 1,767 build jobs with 13 prior warnings, replay of the seven new library modules, 104 focused queries and the independent walk over 56,451 declarations from 50,287 roots. Only propext, Classical.choice and Quot.sound appeared. [Reader](checks/RelationReader.lean) and [physical](checks/RelationPhysical.lean) regressions compiled and replayed in that order. The latter compares first times and output cells on cuts, bit mutations and cap boundaries, including a nine-state carry.

## Comparison reader

21 December 2026 · EQ-006 · 1601–1615 · [c7965e44](https://github.com/david-arruga/atl-lean-formalization/commit/c7965e44019eee4f4a0c97b434d470856414ecfe) · [Comparison reader](docs/coalition-refinement.md#comparison-reader)

The first source revision [9a105436](https://github.com/david-arruga/atl-lean-formalization/commit/9a1054363e8c5532b246f85cd65a4e1877cc319e) passed 1,758 build jobs and replay of all 1,756 modules. The linear extension passed 1,760 jobs, replay of both additional modules, all 70 focused queries and [the independent walk](checks/KernelDependencies.lean) from 49,771 roots through 55,935 declarations. Only propext, Classical.choice and Quot.sound appeared. [Reader regressions](checks/RelationReader.lean) compiled and replayed. They include all 131,071 words through length 16, cut and bit mutations, both sides of the player cap, unequal state counts from 1 through 33 and a well-framed invalid intersection. The first combined Audit.lean run was interrupted and restarted separately. Full audit evidence is pending at this checkpoint.

## Consolidated inventory

The [roadmap](ROADMAP.md) assigns all 118 entries to proof groups. The reference targets include 65 proved entries and five definitions, with no partial or open entries. The [full breakdown](ROADMAP.md#how-to-read-the-inventory) separates proof routes, independent comparisons and counterexamples. Four interface groups record additional work outside the catalogue. The agreement interface and the semantic support results are now verified.

The [bibliography](BIBLIOGRAPHY.md) has 29 entries. Selected passages were consulted in 22 works, six are leads and one checks a convention. External code snapshots are listed separately in the [software inventory](docs/mechanization-review.md) and [machine comparison](docs/machine-reductions.md). The [audit](docs/audit-2026-12-13.md) describes the earlier 106-file baseline.

| Family | Definitions | Proved | Partial | Open | Total |
|---|---:|---:|---:|---:|---:|
| [Games and semantics](THEOREM_CATALOGUE.md#games-and-semantics) | 4 | 15 | 0 | 0 | 19 |
| [Fixed points, strategies and dualities](THEOREM_CATALOGUE.md#fixed-points-strategies-and-dualities) | 0 | 15 | 0 | 1 | 16 |
| [Equivalence and expressive power](THEOREM_CATALOGUE.md#equivalence-and-expressive-power) | 0 | 13 | 1 | 0 | 14 |
| [Deduction and model existence](THEOREM_CATALOGUE.md#deduction-and-model-existence) | 1 | 16 | 0 | 0 | 17 |
| [Models and alternative presentations](THEOREM_CATALOGUE.md#models-and-alternative-presentations) | 0 | 5 | 2 | 1 | 8 |
| [Model checking](THEOREM_CATALOGUE.md#model-checking) | 0 | 8 | 0 | 5 | 13 |
| [Satisfiability, validity and reductions](THEOREM_CATALOGUE.md#satisfiability-validity-and-reductions) | 0 | 19 | 3 | 9 | 31 |
| **Total** | 5 | 91 | 6 | 16 | 118 |

The catalogue links to 5,145 distinct Lean declarations, including eight results in separate diagnostics. MC-006 through MC-008 establish P-completeness for the explicit language. MC-005 establishes [O(mℓ) indexed time](docs/ahk52.md) under the stated input and operation conventions. Counts include alternatives and tests and do not estimate project completion.

## Source determinacy

21 December 2026 · EQ-006 · 1595–1600 · [a6dabe22](https://github.com/david-arruga/atl-lean-formalization/commit/a6dabe228d220999af39c75f7f049c37c261af3d) · [Source determinacy](docs/coalition-refinement.md#source-determinacy)

Lean 4.33.1 passed 1,745 build jobs with 13 prior warnings, 181 focused axiom queries and replay of the 44 changed library modules since b4abad58. The first 42 were replayed before adding the two converse modules, then both additions were replayed. The independent dependency walk visited 55,095 declarations from 48,932 roots with only propext, Classical.choice and Quot.sound. [DeterminedSimulation](checks/DeterminedSimulation.lean) exercised 128 source-turn comparisons and a target-turn mismatch, with seven earlier tests in the same compile and replay batch. A separate clean build of the 1,727-job stage was extended to 1,743 jobs. Its partial whole-project replay was interrupted to prioritize the full 1,745-job revision. Both trees then built the final revision. The independent copy reproduced the focused queries and the dependency walk.

**Whole-project checks at a6dabe22.** Both runs of `lake env leanchecker -v ATL` replayed exactly the same 1,743 distinct modules. Each set equals the source inventory including the root. The full `lake env lean Audit.lean` run returned exactly 7,188 distinct requested names, with no extra or missing results. Only the same three standard axioms appeared. The 181 new public theorem queries were also checked as a separate group. No catalogue status was promoted.

All 15 regression modules below compiled and replayed on the final revision. The independent tree also ran the same batch before the last two converse modules were added. Both runs reported the same modules.

```sh
lake build
lake env lean Audit.lean
lake env leanchecker -v ATL
lake env lean checks/KernelDependencies.lean
mkdir -p .lake/build/lib/lean/checks
for test in CoalitionRounds CoalitionMatrices RelationBoard RelationWords ComplementTest \
  DeterminedSimulation SignatureBoundary SerialComparison RelationMatrix Arrival \
  ListedProject ListedProjectPipe ListedProjectResolve ListedProjectModel ListedProjectExpand
do
  lake env lean -o ".lake/build/lib/lean/checks/$test.olean" "checks/$test.lean" || exit 1
  lake env leanchecker -v "checks.$test" || exit 1
done
```

## Positive next and dual operators

21 December 2026 · EQ-006 · 1589–1594 · [5d34d8c9](https://github.com/david-arruga/atl-lean-formalization/commit/5d34d8c98437ca3a0816969a90f412fb38c78fc2) · [Positive next and dual operators](docs/coalition-refinement.md#positive-next-and-dual-operators)

Lean 4.33.1 passed 1,739 jobs with 13 prior warnings, 167 focused queries and replay of all 38 changed library modules since b4abad58. The independent walk visited 55,076 declarations from 48,913 roots with only propext, Classical.choice and Quot.sound. Both coalition tests, RelationWords, RelationBoard, SerialComparison, SignatureBoundary and [ComplementTest](checks/ComplementTest.lean) compiled and replayed. The new test compares 256 ordered pairs with direct row-forward and column-backward quantifiers. On the reversed witness the two original modes accept and the new mode returns false.

## Ordinary matching and growth

21 December 2026 · EQ-006 · 1583–1588 · [8dec23c1](https://github.com/david-arruga/atl-lean-formalization/commit/8dec23c18b2d84adf76d050bd487092f1078c284) · [Ordinary matching and growth](docs/coalition-refinement.md#ordinary-matching-and-growth)

Lean 4.33.1 passed 1,733 jobs with 13 prior warnings, 139 focused axiom queries and replay of all 31 changed library modules since b4abad58. The independent walk visited 55,003 declarations from 48,840 roots with only propext, Classical.choice and Quot.sound. [SerialComparison](checks/SerialComparison.lean) and RelationWords compiled and replayed. The graph test covers 98 comparisons with exact output lengths and 24 variable-player runs checking acceptance, probe counts and rejection with one player over the cap. The earlier full run at 10911735 also passed 7,085 queries and 1,718 module replays. The 41 Arrival, Listed, IndexStress and predecessor regression modules compiled and replayed with the exposed profile lemmas.

## Comparison words

21 December 2026 · EQ-006 · 1575–1582 · [1fcf0294](https://github.com/david-arruga/atl-lean-formalization/commit/1fcf0294c35892efdad73529f6a47397560bd37a) · [Comparison words](docs/coalition-refinement.md#comparison-words)

Lean 4.33.1 passed 1,727 jobs with the prior 13 warnings, 113 focused queries and replay of all 25 changed library modules since b4abad58. The independent walk visited 54,911 declarations from 48,752 roots with only propext, Classical.choice and Quot.sound. [RelationWords](checks/RelationWords.lean), RelationBoard, SignatureBoundary and both coalition regressions compiled and replayed. The word test covers 256 combinations of label pairs, masks, modes and presentations, including invalidity on either side. It also checks every proper truncation of two samples, appended bits and concatenation, every single-bit flip in one valid word, over-cap rejection and a probe increase from 2 to 34 on equivalent inputs.

## Uniform signature obstructions

21 December 2026 · REP-004 · 1570–1574 · [10911735](https://github.com/david-arruga/atl-lean-formalization/commit/10911735c53763d9771f9c0e245007c2cad0fc79) · [Uniform signature obstructions](docs/arrival-wire.md#uniform-signature-obstructions)

Lean 4.33.1 passed 1,719 jobs with 13 prior warnings, 78 focused axiom queries and replay of all 17 changed library modules since b4abad58. The independent walk visited 54,728 declarations from 48,575 roots with only propext, Classical.choice and Quot.sound. [SignatureBoundary](checks/SignatureBoundary.lean) compiled and replayed. It tests lengths zero through nine, a three-bit decoder using every shorter word, and 80 combinations of state count and label in the two presentations.

## Materialized relation tests

21 December 2026 · EQ-006 · 1562–1569 · [e0fa142f](https://github.com/david-arruga/atl-lean-formalization/commit/e0fa142fe55930eeeb91d3c841d33bde7a2be632) · [Materialized relation tests](docs/coalition-refinement.md#materialized-relation-tests)

Lean 4.33.1 passed 1,714 jobs with 13 prior warnings, 56 focused axiom queries and replay of all 12 changed library modules since b4abad58. The independent walk visited 54,644 declarations from 48,491 roots with only propext, Classical.choice and Quot.sound. [RelationMatrix](checks/RelationMatrix.lean) compiled and replayed separately. An independent direct quantifier test compared 256 pairs of two-by-two Boolean outcome patterns in four masks and both modes, including exact probe counts. Duplicate replies preserve truth and change the count. Both coalition regressions and [RelationBoard](checks/RelationBoard.lean) compiled and replayed. The latter tests reversed inputs, invalid intersections, duplicate memberships, 20 delayed mismatches and mutual simulation without bisimulation.

## Deletion rounds

21 December 2026 · EQ-006 · 1559–1561 · [e38b1184](https://github.com/david-arruga/atl-lean-formalization/commit/e38b1184f75c610c165b50744fa84d4cb4433107) · [Deletion rounds](docs/coalition-refinement.md#deletion-rounds)

Lean 4.33.1 passed 1,706 build jobs with 13 prior warnings, replay of the three additions and 21 focused axiom queries. The independent walk visited 54,452 declarations from 48,299 roots and reported only propext, Classical.choice and Quot.sound. [CoalitionRounds](checks/CoalitionRounds.lean) and [CoalitionMatrices](checks/CoalitionMatrices.lean) compiled and replayed. The five-state test retains the roots for A at every round but eliminates them for the complement even with only forward matching. A repeated state also tests redundant coverage.

## Literal model translation

21 December 2026 · Blocks 1539–1555 · [c02fde36](https://github.com/david-arruga/atl-lean-formalization/commit/c02fde36a780a705dee191f174b59cdcfa03ce9c) · Blocks 1556–1558 · [fa4997a8](https://github.com/david-arruga/atl-lean-formalization/commit/fa4997a88f60e1e48ef6938e29ba4dd42658502f) · [Comparison](docs/arrival-wire.md#comparison-with-lmo08)

[Two widths](ATL/Encoding/ListedProjectExpandPoint.lean), [reference split](ATL/Encoding/ListedProjectExpandSplit.lean), [prefix search](ATL/Encoding/ListedProjectExpandSeek.lean), [restoration](ATL/Encoding/ListedProjectExpandLookup.lean) and [full table](ATL/Encoding/ListedProjectExpandTable.lean) give the literal frame. [Physical execution](ATL/Encoding/ListedProjectExpandPhysical.lean), [composition](ATL/Encoding/ListedProjectExpandCompose.lean) and [first halt](ATL/Encoding/ListedProjectExpandComparison.lean) connect the two tape banks. [Coordinate costs](ATL/Encoding/ListedProjectExpandUniform.lean), [activity](ATL/Encoding/ListedProjectExpandActive.lean) and [separation](ATL/Encoding/ListedProjectExpandSeparation.lean) distinguish three hypotheses on the same program.

[ListedProjectExpand](checks/ListedProjectExpand.lean) compiled and replayed. Seven sizes each exercise two transition patterns and the diagonal. Three physical runs check output positions, blanks and the final tick. The first checkpoint passed 1,700 build jobs, projection replay, 275 queries and the independent walk over 54,365 declarations. At the second, Lean 4.33.1 passed 1,703 jobs with the 13 baseline warnings, the additional modules replayed, all 286 projection queries passed and 48,251 roots reached 54,404 declarations with only propext, Classical.choice and Quot.sound. The full final kernel replay passed for 1,701 modules. The 6,925 queries from the reverse model checkpoint and the final 286 projection queries cover all 7,007 distinct names in Audit.lean, with 204 in common. This is coverage across revisions. The independent dependency traversal ran on the final Lean tree. A separate full run at the intermediate expander checkpoint passed 6,989 queries and replayed 1,696 modules. The final focused run repeated CoalitionMatrices, Arrival and ListedProjectExpand with kernel replay. The 46 new catalogue links resolve to the named declarations, bringing the unique link count to 5,015. See the [earlier complete run](#reverse-model-machine) and the [audit instructions](docs/audit-2026-12-13.md#reproduction).

## Reverse model machine

21 December 2026 · Blocks 1522–1538 · [8fa550bb](https://github.com/david-arruga/atl-lean-formalization/commit/8fa550bb2b0673b51b8e60f7f087ea486bfdc884) · [Contract](docs/listed-ats.md#reverse-model-machine)

[Control](ATL/Encoding/ListedProjectControlModel.lean), [header](ATL/Encoding/ListedProjectHeader.lean), [cut](ATL/Encoding/ListedProjectCut.lean), [dense arities](ATL/Encoding/ListedProjectDense.lean), [transfer](ATL/Encoding/ListedProjectConnect.lean), [rows](ATL/Encoding/ListedProjectRows.lean) and [frame](ATL/Encoding/ListedProjectFrame.lean) give the stack execution. [Tapes](ATL/Encoding/ListedProjectMachine.lean), [input](ATL/Encoding/ListedProjectReader.lean), [prices](ATL/Encoding/ListedProjectTotal.lean) and [comparison](ATL/Encoding/ListedProjectComparison.lean) complete the model theorem.

Lean 4.33.1 passed lake build (1,683 jobs, 13 existing warnings), kernel replay (1,681 modules), all 6,925 axiom queries and the independent walk (47,690 roots, 53,843 declarations, only propext, Classical.choice and Quot.sound). All four new projection checks compiled and replayed together. [Model tests](checks/ListedProjectModel.lean) include 36 frame and suffix pairs, four invalid variations and three ordinary input executions with cell and halt inspection. The invalid tests do not establish an arbitrary-word time bound.

## Physical intersection

21 December 2026 · Blocks 1511–1521 · [f675f7e9](https://github.com/david-arruga/atl-lean-formalization/commit/f675f7e9288a5a6975d4d27339c39cbced5b9efe) · [Resolution](docs/listed-ats.md#physical-intersection)

[Intersection](ATL/Encoding/ListedProjectIntersection.lean), [comparison](ATL/Encoding/ListedProjectCompare.lean), [membership](ATL/Encoding/ListedProjectMember.lean), [returns](ATL/Encoding/ListedProjectReturn.lean) and [round](ATL/Encoding/ListedProjectRound.lean) implement one candidate. [Codes](ATL/Encoding/ListedProjectCodes.lean), [descent](ATL/Encoding/ListedProjectDescent.lean) and [singleton](ATL/Encoding/ListedProjectSingleton.lean) prove exhaustiveness and uniqueness. [Groups](ATL/Encoding/ListedProjectGroups.lean), [row](ATL/Encoding/ListedProjectRow.lean) and [physical](ATL/Encoding/ListedProjectPhysical.lean) give first halt, validity and conditional output.

The 1,666-job build retained the 13 baseline warnings. The projection modules replayed, 129 focused queries passed, and the independent walk visited 53,293 declarations from 47,140 roots with the three standard axioms only. [ListedProjectResolve](checks/ListedProjectResolve.lean) compiled and replayed over 169 ordered pairs and six mixed rows.

## Generating all projections

21 December 2026 · Blocks 1500–1510 · [3ffcd898](https://github.com/david-arruga/atl-lean-formalization/commit/3ffcd89846cdb971e4ef2a0210e468c50c9b1437) · [Projection from a directory](docs/listed-ats.md#generating-all-projections)

[Driver](ATL/Encoding/ListedProjectDriver.lean), [increment](ATL/Encoding/ListedProjectIncrement.lean), [unary input](ATL/Encoding/ListedProjectUnary.lean), [records](ATL/Encoding/ListedProjectRecords.lean) and [budget](ATL/Encoding/ListedProjectBudget.lean) consume Layer.stream. [Preparation](ATL/Encoding/ListedProjectPrepare.lean), [sizes](ATL/Encoding/ListedProjectSizes.lean) and [restoration](ATL/Encoding/ListedProjectRestore.lean) recover its input. [Wiring](ATL/Encoding/ListedProjectPipe.lean), [first halt](ATL/Encoding/ListedProjectHalt.lean) and [bound](ATL/Encoding/ListedProjectBound.lean) connect the two on one bank of fifteen tapes.

The previous checkpoint completed all 6,763 axiom queries and 29 earlier regressions with replay. The new build completed 1,655 jobs with 13 prior warnings. All 20 projection modules replayed. All 84 projection queries passed. The independent walk covered 52,966 declarations from 46,828 roots with only the three standard axioms. [Pipe](checks/ListedProjectPipe.lean) compiled and replayed including mixed menus, empty proposals, non-power-of-two widths, singleton menus and the last physical commit. A trial with 32 singleton players was slow in the host evaluator and was interrupted. The retained regression caps that sweep at twelve players and separately reaches 33 choices for one player. No native performance inference is intended.

## Physical projection

21 December 2026 · Blocks 1491–1499 · [f847e9cf](https://github.com/david-arruga/atl-lean-formalization/commit/f847e9cf84cfecaae86005d355bf6f6add11733a) · [Selection on tapes](docs/listed-ats.md#physical-projection)

[Control](ATL/Encoding/ListedProjectControl.lean), [borrow](ATL/Encoding/ListedProjectBorrow.lean) and [fields](ATL/Encoding/ListedProjectFields.lean) implement local operations. [Proposal](ATL/Encoding/ListedProjectProposal.lean), [scan](ATL/Encoding/ListedProjectScan.lean) and [menu](ATL/Encoding/ListedProjectMenu.lean) account for every bit and distinguish exhaustion. [Tape](ATL/Encoding/ListedProjectTape.lean), [cursor](ATL/Encoding/ListedProjectCursor.lean) and [cost](ATL/Encoding/ListedProjectCost.lean) establish first halt and linear time from prepared actions.

Lean 4.33.1 built 1,644 jobs with 13 prior warnings. Kernel replay covered 1,642 modules. The 42 new axiom queries passed. The independent walk visited 52,532 declarations from 46,394 roots with only propext, Classical.choice and Quot.sound. [ListedProject](checks/ListedProject.lean) compiled and replayed, including 360 small traces, 24 power boundary traces and 48 profile traversals. Full Audit and the wider regression suite were still running at this checkpoint.

## Model and word interfaces

21 December 2026 · [Blocks 1472–1490](https://github.com/david-arruga/atl-lean-formalization/tree/9e032754df9fdc6d56703bc88fff8649bfb65baa) · [Forward translation](docs/arrival-wire.md)

| Block | Checked result |
|---|---|
| 1472 | [ArrivalBareSource](ATL/Encoding/ArrivalBareSource.lean) splits the two models from the query and counts over arbitrary suffixes. |
| 1473 | [ArrivalBarePrime](ATL/Encoding/ArrivalBarePrime.lean) preserves the suffix across the restoring pass and address construction. |
| 1474 | [ArrivalBarePilot](ATL/Encoding/ArrivalBarePilot.lean) reaches the directory without reading a query token. |
| 1475 | [ArrivalBareFeed](ATL/Encoding/ArrivalBareFeed.lean) proves the same directory endpoint above any continuation. |
| 1476 | [ArrivalBareHalt](ATL/Encoding/ArrivalBareHalt.lean) proves identical first halts including the empty suffix. |
| 1477 | [ArrivalBareTranslation](ATL/Encoding/ArrivalBareTranslation.lean) recovers the model bits on a physical tape. |
| 1478 | [ArrivalBareInterface](ATL/Encoding/ArrivalBareInterface.lean) exposes a promised writer and proves independence of the formula. |
| 1479 | [ArrivalGateControl](ATL/Encoding/ArrivalGateControl.lean) adds a standard machine tape to the thirty work tapes. |
| 1480 | [ArrivalGateCheck](ATL/Encoding/ArrivalGateCheck.lean) dispatches the first validator answer with a restoration contract. |
| 1481 | [ArrivalGateSeek](ATL/Encoding/ArrivalGateSeek.lean) finds the right blank and implements a two-tick push. |
| 1482 | [ArrivalGateCopy](ATL/Encoding/ArrivalGateCopy.lean) charges 3N+2 ticks to the input transfer. |
| 1483 | [ArrivalGateHalt](ATL/Encoding/ArrivalGateHalt.lean) proves persistent answers and first rejection. |
| 1484 | [ArrivalGateSuccess](ATL/Encoding/ArrivalGateSuccess.lean) composes the accepted trace through the first physical halt. |
| 1485 | [ArrivalGateWord](ATL/Encoding/ArrivalGateWord.lean) instantiates the restoring validator and proves total word behavior. |
| 1486 | [ArrivalGateModel](ATL/Encoding/ArrivalGateModel.lean) counts all loading steps for a model-only input. |
| 1487 | [ArrivalGateModelHalt](ATL/Encoding/ArrivalGateModelHalt.lean) identifies its first halt and entire output tape. |
| 1488 | [ArrivalBareTable](ATL/Encoding/ArrivalBareTable.lean) reads the shared model without a query and returns the precise residual bits. |
| 1489 | [ArrivalBareGame](ATL/Encoding/ArrivalBareGame.lean) proves the corresponding source codec. |
| 1490 | [ArrivalBareComparison](ATL/Encoding/ArrivalBareComparison.lean) joins machine, table, validity, global bisimulation, initial match and time. |

[Model and word interfaces](docs/arrival-wire.md#model-and-word-interfaces) proves the forward result for a pointed explicit CGS without a query on an ordinary input tape plus 30 binary work tapes. The shared table decodes exactly, matches both carriers by alternating bisimulation and is produced within 831(k+p+q+m)³ simultaneous ticks. A separate checked machine validates complete query-bearing words within 767(N+5)⁶ ticks including translation. REP-004 remains partial because of the representation comparison and the reverse machine.

Lean 4.33.1 completed 1,635 jobs with 13 pre-existing warnings. Kernel replay matched all 1,633 modules. Audit.lean ran 6,721 distinct queries. The independent dependency walk reached 52,178 declarations from 46,040 roots with only propext, Classical.choice and Quot.sound. The [implementation](https://github.com/david-arruga/atl-lean-formalization/commit/bd1915c00a35ae32a9f889600dd08e3b59b7900f) and final test snapshot differ only in checks/ArrivalGate.lean. That regression was recompiled and replayed after its last additions. All 29 regressions in [the reproduction list](docs/arrival-wire.md) compiled and replayed. [Gate](checks/ArrivalGate.lean) checks 75 suffix cases, four model traces, malformed encodings, a valid false query and every one-bit mutation of two games, including a three-state game with simultaneous choices and nested temporal operators.

## Model size and time

21 December 2026 · [Blocks 1461–1471](https://github.com/david-arruga/atl-lean-formalization/tree/0dd9bf967fad46d7e6e3494c6dc3d44ca4c21be0) · [Forward translation](docs/arrival-wire.md)

| Block | Checked result |
|---|---|
| 1461 | [ArrivalMeasureUnits](ATL/Encoding/ArrivalMeasureUnits.lean) bounds local menu sums by the product plus the number of players. |
| 1462 | [ArrivalMeasureRows](ATL/Encoding/ArrivalMeasureRows.lean) bounds all row bits in structural units. |
| 1463 | [ArrivalMeasureScans](ATL/Encoding/ArrivalMeasureScans.lean) charges both scans to the actual row segment. |
| 1464 | [ArrivalMeasureSetup](ATL/Encoding/ArrivalMeasureSetup.lean) prices all initialization without the formula. |
| 1465 | [ArrivalMeasureLayers](ATL/Encoding/ArrivalMeasureLayers.lean) bounds generation of all intermediate suffixes. |
| 1466 | [ArrivalMeasureDirectory](ATL/Encoding/ArrivalMeasureDirectory.lean) bounds the directory and row calls in model units. |
| 1467 | [ArrivalMeasureTransfer](ATL/Encoding/ArrivalMeasureTransfer.lean) cancels the query in the final transfers. |
| 1468 | [ArrivalMeasureTime](ATL/Encoding/ArrivalMeasureTime.lean) proves the structural bound and fixed-signature corollary. |
| 1469 | [ArrivalMeasureTriangle](ATL/Encoding/ArrivalMeasureTriangle.lean) computes the exact unary payload on a single varying menu. |
| 1470 | [ArrivalMeasureLower](ATL/Encoding/ArrivalMeasureLower.lean) lifts cubic inspection cost to the actual first halt. |
| 1471 | [ArrivalMeasureSeparation](ATL/Encoding/ArrivalMeasureSeparation.lean) separates the smaller estimate and the two signature components. |

[Model size and time](docs/arrival-wire.md#model-size-and-time) bounds the same first physical halt by 802(k+p+q+m)³. The query cancels exactly. Bounded signatures yield cubic time in q+m. Even one player on one state forces cubic time for this scan when m grows. With q+m fixed, either signature component can force arbitrarily long runs.

Lean 4.33.1 completed 1,616 jobs with 13 pre-existing warnings. Kernel replay matched all 1,614 modules. Audit.lean ran 6,676 distinct queries. The independent dependency walk reached 51,881 declarations from 45,747 roots with only propext, Classical.choice and Quot.sound. Measure, Engine, Prefix, Prime, Census, Feed, RowMachine and Ticket compiled and replayed. [Measure](checks/ArrivalMeasure.lean) checks 50 query substitutions and 32 triangular payloads.

## The complete validated run

21 December 2026 · [Blocks 1448–1460](https://github.com/david-arruga/atl-lean-formalization/tree/4ace60366ec2ad958836c58ff611a035f1b687b7) · [Forward translation](docs/arrival-wire.md)

| Block | Checked result |
|---|---|
| 1448 | [ArrivalEngineWiring](ATL/Encoding/ArrivalEngineWiring.lean) assigns register roles to the same thirty stacks. |
| 1449 | [ArrivalEngineControl](ATL/Encoding/ArrivalEngineControl.lean) defines finite dispatch and two final transfers. |
| 1450 | [ArrivalEngineCalls](ATL/Encoding/ArrivalEngineCalls.lean) proves one-step simulation with the saved data. |
| 1451 | [ArrivalEngineSegment](ATL/Encoding/ArrivalEngineSegment.lean) resumes the counting pass after the first width calculation. |
| 1452 | [ArrivalEngineSetup](ATL/Encoding/ArrivalEngineSetup.lean) reaches the directory without reloading any tape. |
| 1453 | [ArrivalEngineDirectory](ATL/Encoding/ArrivalEngineDirectory.lean) appends incoming references to the original identities. |
| 1454 | [ArrivalEngineTransfer](ATL/Encoding/ArrivalEngineTransfer.lean) reverses two stacks onto the unconsumed query. |
| 1455 | [ArrivalEngineHalt](ATL/Encoding/ArrivalEngineHalt.lean) proves the exact final stack and first halt. |
| 1456 | [ArrivalEngineBound](ATL/Encoding/ArrivalEngineBound.lean) charges the two reversals to final word length. |
| 1457 | [ArrivalEnginePhysical](ATL/Encoding/ArrivalEnginePhysical.lean) implements each simultaneous stack step in two tape ticks. |
| 1458 | [ArrivalEngineTicks](ATL/Encoding/ArrivalEngineTicks.lean) proves the first physical halt and explicit cubic bound. |
| 1459 | [ArrivalEngineWriter](ATL/Encoding/ArrivalEngineWriter.lean) proves all-word agreement for the guarded writer. |
| 1460 | [ArrivalEngineTranslation](ATL/Encoding/ArrivalEngineTranslation.lean) connects the actual output tape to global bisimulation and the query. |

[The complete validated run](docs/arrival-wire.md#the-complete-validated-run) takes the original bits on one of thirty tapes. By the first halt the same tape holds the complete shared word. The physical budget is 282N³+142N²+150N+76 for N input bits. The guard agrees with decoding on arbitrary words but its cost is excluded.

Lean 4.33.1 completed 1,605 jobs with 13 pre-existing warnings. Kernel replay covered every one of the 1,603 tracked modules and also saw the subsequent local ArrivalMeasureUnits. Audit.lean ran 6,641 distinct queries. The independent dependency walk reached 51,779 declarations from 45,646 roots with only propext, Classical.choice and Quot.sound. Engine, Prefix, Prime, Census, Feed, RowMachine and Ticket compiled and replayed. [Engine](checks/ArrivalEngine.lean) checks 68 games with mutations and four physical traces including every output cell.

## Reading and writing the prefix

21 December 2026 · [Blocks 1436–1447](https://github.com/david-arruga/atl-lean-formalization/tree/5a822d71fce2fcdd497ef10149d3c1df1491eda0) · [Forward translation](docs/arrival-wire.md)

| Block | Checked result |
|---|---|
| 1436 | [ArrivalPilotControl](ATL/Encoding/ArrivalPilotControl.lean) reads headers, retaining the two fields shared by both formats. |
| 1437 | [ArrivalPilotFields](ATL/Encoding/ArrivalPilotFields.lean) loads signature counts and computes the source width. |
| 1438 | [ArrivalPilotPoint](ATL/Encoding/ArrivalPilotPoint.lean) saves the original point and duplicates the width. |
| 1439 | [ArrivalPilotHalt](ATL/Encoding/ArrivalPilotHalt.lean) reaches the exact suffix on every valid encoding. |
| 1440 | [ArrivalPreambleControl](ATL/Encoding/ArrivalPreambleControl.lean) defines prefix emission on fifteen stacks. |
| 1441 | [ArrivalPreambleFields](ATL/Encoding/ArrivalPreambleFields.lean) writes the two sizes and reverses the saved point. |
| 1442 | [ArrivalPreamblePoint](ATL/Encoding/ArrivalPreamblePoint.lean) proves exact zero extension to the target width. |
| 1443 | [ArrivalPreambleCounter](ATL/Encoding/ArrivalPreambleCounter.lean) charges each identity write including carries. |
| 1444 | [ArrivalPreambleIdentity](ATL/Encoding/ArrivalPreambleIdentity.lean) emits all source states in increasing order. |
| 1445 | [ArrivalPreambleHalt](ATL/Encoding/ArrivalPreambleHalt.lean) erases the exclusive final counter and proves the first halt. |
| 1446 | [ArrivalPreambleBound](ATL/Encoding/ArrivalPreambleBound.lean) bounds all prefix operations including scratch transfers. |
| 1447 | [ArrivalPreambleJoin](ATL/Encoding/ArrivalPreambleJoin.lean) splits the complete shared word at the two remaining transfers. |

[Reading and writing the prefix](docs/arrival-wire.md#reading-and-writing-the-prefix) reads all signature fields and the point from the raw validated bits. A second control widens the point and emits every identity reference. Both first halts have quadratic upper bounds. Their concatenation with the directory and final transfers is the next obligation.

Lean 4.33.1 completed 1,592 jobs with 13 pre-existing warnings. Kernel replay matched all 1,590 modules. Audit.lean ran 6,602 distinct queries. The independent dependency walk reached 51,414 declarations from 45,281 roots with only propext, Classical.choice and Quot.sound. Prefix, Prime, Census, Feed, RowMachine and Ticket compiled and replayed. [Prefix](checks/ArrivalPrefix.lean) checks 153 varying-row games and 20 diagonal or rotating games.

## Widths and addresses

21 December 2026 · [Blocks 1425–1435](https://github.com/david-arruga/atl-lean-formalization/tree/de01fde247f063451e796ee59758689a8256fc33) · [Forward translation](docs/arrival-wire.md)

| Block | Checked result |
|---|---|
| 1425 | [ArrivalGaugeControl](ATL/Encoding/ArrivalGaugeControl.lean) defines width and address modes on the same bank. |
| 1426 | [ArrivalGaugeIncrement](ATL/Encoding/ArrivalGaugeIncrement.lean) charges carry and return to one binary increment. |
| 1427 | [ArrivalGaugeLoop](ATL/Encoding/ArrivalGaugeLoop.lean) recovers minimal and padded digits after repeated increments. |
| 1428 | [ArrivalGaugeOutput](ATL/Encoding/ArrivalGaugeOutput.lean) restores unary marks and emits width and padding. |
| 1429 | [ArrivalGaugeHalt](ATL/Encoding/ArrivalGaugeHalt.lean) proves the first halt for both tasks. |
| 1430 | [ArrivalLocalSegment](ATL/Encoding/ArrivalLocalSegment.lean) composes finite runs through the first halt of a subroutine. |
| 1431 | [ArrivalPrimeControl](ATL/Encoding/ArrivalPrimeControl.lean) wires the two width calls, count and initial address. |
| 1432 | [ArrivalPrimeCalls](ATL/Encoding/ArrivalPrimeCalls.lean) proves each dispatch reads only the selected tops. |
| 1433 | [ArrivalPrimePrepare](ATL/Encoding/ArrivalPrimePrepare.lean) connects the four intermediate stack configurations. |
| 1434 | [ArrivalPrimeBound](ATL/Encoding/ArrivalPrimeBound.lean) proves a quadratic first halt for the setup. |
| 1435 | [ArrivalPrimeWriter](ATL/Encoding/ArrivalPrimeWriter.lean) connects the two timed calls and proves all-word agreement. |

[Widths and addresses](docs/arrival-wire.md#widths-and-addresses) computes both widths, capacity and the padded address of the first hit on fifteen tapes from unary signature counts and a validated row suffix. First completion takes at most twice 19N²+31N+19 ticks. The writer still reads the header and assembles the answer externally.

Lean 4.33.1 completed 1,580 jobs with 13 pre-existing warnings. Kernel replay matched all 1,578 modules. Audit.lean ran 6,567 distinct queries. The independent dependency walk reached 51,131 declarations from 44,998 roots with only propext, Classical.choice and Quot.sound. Prime, Census, Feed, RowMachine and Ticket compiled and replayed. [Prime](checks/ArrivalPrime.lean) checks 155 counter cases and 16 games with mutations.

## Counting and restoring rows

21 December 2026 · [Blocks 1414–1424](https://github.com/david-arruga/atl-lean-formalization/tree/654e533678e5dc46a313c4e12e12f72d290118fb) · [Forward translation](docs/arrival-wire.md)

| Block | Checked result |
|---|---|
| 1414 | [ArrivalCensusControl](ATL/Encoding/ArrivalCensusControl.lean) defines the fifteen-stack counting pass with a history stack. |
| 1415 | [ArrivalCensusMultiply](ATL/Encoding/ArrivalCensusMultiply.lean) reuses the menu product with a new connection to the history stack. |
| 1416 | [ArrivalCensusMenus](ATL/Encoding/ArrivalCensusMenus.lean) counts profiles independently of identifier width. |
| 1417 | [ArrivalCensusFields](ATL/Encoding/ArrivalCensusFields.lean) counts complete destination fields with multiplicity. |
| 1418 | [ArrivalCensusRow](ATL/Encoding/ArrivalCensusRow.lean) accounts for one start and one hit per profile. |
| 1419 | [ArrivalCensusRestore](ATL/Encoding/ArrivalCensusRestore.lean) restores all consumed bits and row marks. |
| 1420 | [ArrivalLocalHalt](ATL/Encoding/ArrivalLocalHalt.lean) lifts first completion to the two-phase tape implementation. |
| 1421 | [ArrivalCensusHalt](ATL/Encoding/ArrivalCensusHalt.lean) proves the exact result and first halt from the original suffix. |
| 1422 | [ArrivalCensusBound](ATL/Encoding/ArrivalCensusBound.lean) charges intermediate products to the destination segment. |
| 1423 | [ArrivalCensusWriter](ATL/Encoding/ArrivalCensusWriter.lean) recovers the shared word without a pre-cut list of rows. |
| 1424 | [ArrivalCensusTranslation](ATL/Encoding/ArrivalCensusTranslation.lean) connects both call costs to the global bisimulation and query. |

[Counting and restoring rows](docs/arrival-wire.md#counting-and-restoring-rows) replaces Slices.parse in the executable forward writer. From signature counts and the original identifier width, fifteen stacks compute q+m and restore the row suffix in at most 11N²+17N+3 local transitions. The width and initial address computations still belong to the caller at this checkpoint.

Lean 4.33.1 completed 1,569 jobs with 13 pre-existing warnings. Kernel replay matched all 1,567 modules. Audit.lean ran 6,531 distinct queries. The independent dependency walk reached 50,833 declarations from 44,700 roots with only propext, Classical.choice and Quot.sound. Census, Feed, RowMachine, Ticket, Generate and Slices compiled and replayed. [Census](checks/ArrivalCensus.lean) covers 63 varying-row games, 20 diagonal or rotating games, truncations, trailing bits and nine tape checks including a private zero-width case.

## Continuous directory execution

21 December 2026 · [Blocks 1399–1413](https://github.com/david-arruga/atl-lean-formalization/tree/a5fa355a26deb6611f0c8f2fd00c48303ccba78b) · [Forward translation](docs/arrival-wire.md)

| Block | Checked result |
|---|---|
| 1399 | [ArrivalFeedControl](ATL/Encoding/ArrivalFeedControl.lean) defines a single finite rule with ten additional binary stacks. |
| 1400 | [ArrivalFeedFields](ATL/Encoding/ArrivalFeedFields.lean) copies labels, restores their mask and initializes the original state width. |
| 1401 | [ArrivalFeedMultiply](ATL/Encoding/ArrivalFeedMultiply.lean) executes multiplication via unary copies and erasure. |
| 1402 | [ArrivalFeedMenus](ATL/Encoding/ArrivalFeedMenus.lean) computes the exact destination length while reversing the menus. |
| 1403 | [ArrivalFeedInvoke](ATL/Encoding/ArrivalFeedInvoke.lean) enters the verified row control after its already executed prefix. |
| 1404 | [ArrivalFeedRow](ATL/Encoding/ArrivalFeedRow.lean) locates and copies the original successors before invoking the row. |
| 1405 | [ArrivalFeedDirectory](ATL/Encoding/ArrivalFeedDirectory.lean) threads the register, references, directory and untouched suffix. |
| 1406 | [ArrivalFeedHalt](ATL/Encoding/ArrivalFeedHalt.lean) identifies the first halt of the uninterrupted pass. |
| 1407 | [ArrivalFeedCost](ATL/Encoding/ArrivalFeedCost.lean) charges each partial product to the destination bits of its row. |
| 1408 | [ArrivalFeedBound](ATL/Encoding/ArrivalFeedBound.lean) bounds the complete pass by 132N³+50N²+32N+1 local transitions. |
| 1409 | [ArrivalFeedInput](ATL/Encoding/ArrivalFeedInput.lean) connects the original word, exclusive address and final stacks. |
| 1410 | [ArrivalFeedWriter](ATL/Encoding/ArrivalFeedWriter.lean) recovers the exact shared word after functional validation and setup. |
| 1411 | [ArrivalFeedPhysical](ATL/Encoding/ArrivalFeedPhysical.lean) realizes the rule with simultaneous local tape operations. |
| 1412 | [ArrivalFeedTicks](ATL/Encoding/ArrivalFeedTicks.lean) establishes exact first completion and a cubic bound on thirty tapes. |
| 1413 | [ArrivalFeedTranslation](ATL/Encoding/ArrivalFeedTranslation.lean) connects the global bisimulation, query and physical bound and proves sharpness. |

[Continuous directory execution](docs/arrival-wire.md#continuous-directory-execution) consumes the original row segment in one run on thirty simultaneous tapes. The first halt costs at most 264N³+100N²+64N+2 ticks and is cubic on the diagonal family. It leaves the query untouched, two output stacks and the exact exclusive address. The functional writer agrees on every word. REP-004 stays partial. Validation, initial capacity and register preparation, output assembly, source-size conventions and the reverse machine remain open. No scope change.

Lean 4.33.1 completed 1,558 jobs with 13 pre-existing warnings. Isolated kernel replay matched all 1,556 modules. Audit.lean ran 6,497 distinct queries. The repository dependency walk reached 50,632 declarations from 44,501 roots with only propext, Classical.choice and Quot.sound. All 23 checks in the [reproduction list](docs/arrival-wire.md) compiled and replayed. [Feed](checks/ArrivalFeed.lean) covers 256 independent menu products, 16 games and their malformed variants, and six physical runs including the last pending tick.

## Integrated row execution

21 December 2026 · [Blocks 1384–1398](https://github.com/david-arruga/atl-lean-formalization/tree/a5fa355a26deb6611f0c8f2fd00c48303ccba78b) · [Forward translation](docs/arrival-wire.md)

| Block | Checked result |
|---|---|
| 1384 | [ArrivalRowBank](ATL/Encoding/ArrivalRowBank.lean) wires fixed observations and operations without moving words. |
| 1385 | [ArrivalRowControl](ATL/Encoding/ArrivalRowControl.lean) defines one control for a whole row. |
| 1386 | [ArrivalRowDispatch](ATL/Encoding/ArrivalRowDispatch.lean) simulates each nested control through its first halt. |
| 1387 | [ArrivalRowSetup](ATL/Encoding/ArrivalRowSetup.lean) copies the labels and produces two ordered menu inputs. |
| 1388 | [ArrivalRowCalls](ATL/Encoding/ArrivalRowCalls.lean) proves the three control transfers and their exact costs. |
| 1389 | [ArrivalRowCleanup](ATL/Encoding/ArrivalRowCleanup.lean) erases the framed cache and the player counter. |
| 1390 | [ArrivalRowHalt](ATL/Encoding/ArrivalRowHalt.lean) identifies the first halt with clean scratch. |
| 1391 | [ArrivalRowAccounting](ATL/Encoding/ArrivalRowAccounting.lean) decomposes the exact sum across rows. |
| 1392 | [ArrivalRowBound](ATL/Encoding/ArrivalRowBound.lean) bounds all first halts and retains the diagonal lower bound. |
| 1393 | [ArrivalRowFuel](ATL/Encoding/ArrivalRowFuel.lean) threads the unused budget through successive calls. |
| 1394 | [ArrivalRowBatch](ATL/Encoding/ArrivalRowBatch.lean) proves success exactly at and above the cumulative threshold. |
| 1395 | [ArrivalRowWriter](ATL/Encoding/ArrivalRowWriter.lean) recovers the shared word and exact remainder for every budget. |
| 1396 | [ArrivalRowPhysical](ATL/Encoding/ArrivalRowPhysical.lean) realizes the integrated control on twenty tapes. |
| 1397 | [ArrivalRowTicks](ATL/Encoding/ArrivalRowTicks.lean) proves the first physical halt including cleanup. |
| 1398 | [ArrivalRowTranslation](ATL/Encoding/ArrivalRowTranslation.lean) connects the tape-time sum to the semantic result. |

[Integrated row execution](docs/arrival-wire.md#integrated-row-execution) accepts one copy of the labels and menus. The twenty-tape control includes cleanup, preserves the register and width and emits the same shared directory. First halts sum to at most 264N³+78N²+34N physical ticks. Input splitting, initialization and final assembly remain outside these calls.

Lean 4.33.1 completed 1,543 jobs with 13 pre-existing warnings. Isolated kernel replay matched all 1,541 modules. Audit.lean ran 6,448 distinct queries. The repository dependency walk reached 50,197 declarations from 44,066 roots with only propext, Classical.choice and Quot.sound. [RowMachine](checks/ArrivalRowMachine.lean), Ticket, Layer, Physical, Stack, Menu and Head compiled and replayed. Fourteen games test the exact budget, one too few and seven spare. Nine rows compare physical phases, heads and tape windows.

## Binary tag construction

21 December 2026 · [Blocks 1374–1383](https://github.com/david-arruga/atl-lean-formalization/tree/5bff57002ddd847a7ee0f7c8862647927aa4541a) · [Forward translation](docs/arrival-wire.md)

| Block | Checked result |
|---|---|
| 1374 | [ArrivalTicketValue](ATL/Encoding/ArrivalTicketValue.lean) preserves the big-endian address invariant up to the exclusive endpoint. |
| 1375 | [ArrivalTicketControl](ATL/Encoding/ArrivalTicketControl.lean) defines finite control for framing and binary increment. |
| 1376 | [ArrivalTicketPass](ATL/Encoding/ArrivalTicketPass.lean) counts payload and carry loops, including return of the high digits. |
| 1377 | [ArrivalTicketFrame](ATL/Encoding/ArrivalTicketFrame.lean) establishes one framed record and the return sweep. |
| 1378 | [ArrivalTicketStream](ATL/Encoding/ArrivalTicketStream.lean) threads a single register across a whole layer. |
| 1379 | [ArrivalTicketHalt](ATL/Encoding/ArrivalTicketHalt.lean) identifies the first halt with the output ready to scan. |
| 1380 | [ArrivalTicketBound](ATL/Encoding/ArrivalTicketBound.lean) bounds all tag calls by 20N²+2N. |
| 1381 | [ArrivalTicketDriver](ATL/Encoding/ArrivalTicketDriver.lean) passes the register across rows and recovers the prepared driver. |
| 1382 | [ArrivalTicketWriter](ATL/Encoding/ArrivalTicketWriter.lean) proves agreement after validation and slicing on every word. |
| 1383 | [ArrivalTicketTranslation](ATL/Encoding/ArrivalTicketTranslation.lean) connects the sum of first halts to the shared translation and query. |

[Binary tag construction](docs/arrival-wire.md#binary-tag-construction) carries the next register between rows. Framing costs at most 20N²+2N. The sum of first halts for generation, tagging and menus is at most 132N³+35N²+6N. The writer agrees on every word. Setup between calls and both complete time comparisons remain open.

Lean 4.33.1 completed 1,528 jobs with 13 pre-existing warnings. Isolated kernel replay matched all 1,526 modules. Audit.lean ran 6,399 distinct queries. The repository dependency walk reached 49,732 declarations from 43,602 roots with only propext, Classical.choice and Quot.sound. All 21 regressions in the [reproduction list](docs/arrival-wire.md) at this checkpoint compiled and replayed. [Ticket](checks/ArrivalTicket.lean) checks 172 endpoint cases including repetitions, 16 games with mutations and a truncated private payload.

## Unary profile generation

21 December 2026 · [Blocks 1364–1373](https://github.com/david-arruga/atl-lean-formalization/tree/69a3095822e4c5e51daa88b028ebbc6075997aad) · [Forward translation](docs/arrival-wire.md)

| Block | Checked result |
|---|---|
| 1364 | [ArrivalLocalController](ATL/Encoding/ArrivalLocalController.lean) parametrizes the fifteen-tape simulation by a local transition rule. |
| 1365 | [ArrivalLayerControl](ATL/Encoding/ArrivalLayerControl.lean) gives the top-symbol profile generation rule. |
| 1366 | [ArrivalLayerFields](ATL/Encoding/ArrivalLayerFields.lean) counts header and payload transfers. |
| 1367 | [ArrivalLayerRecord](ATL/Encoding/ArrivalLayerRecord.lean) extends a suffix and accounts for its new unary length. |
| 1368 | [ArrivalLayerAction](ATL/Encoding/ArrivalLayerAction.lean) proves the ascending action loop with explicit rewinds. |
| 1369 | [ArrivalLayerStep](ATL/Encoding/ArrivalLayerStep.lean) erases the old suffixes and installs the new layer. |
| 1370 | [ArrivalLayerProduct](ATL/Encoding/ArrivalLayerProduct.lean) recovers canonical profile order from the reversed menu. |
| 1371 | [ArrivalLayerCost](ATL/Encoding/ArrivalLayerCost.lean) charges the complete layer to its nonempty output. |
| 1372 | [ArrivalLayerBound](ATL/Encoding/ArrivalLayerBound.lean) bounds all rows and proves bounded execution sufficient. |
| 1373 | [ArrivalLayerHalt](ATL/Encoding/ArrivalLayerHalt.lean) identifies the first halt and the complete final tape configuration. |

[Unary profile generation](docs/arrival-wire.md#unary-profile-generation) runs from dense menu bits on the same local stack model. The sum of first halts over all rows is at most 30N³+15N²+3N. This includes all intermediate layers, erasures and returns. Framing with binary tags and both full time bounds remain open at this checkpoint.

Lean 4.33.1 completed 1,518 jobs with 13 pre-existing warnings. Isolated kernel replay matched all 1,516 modules. Audit.lean ran 6,369 distinct queries. The repository dependency walk reached 49,581 declarations from 43,451 roots with only propext, Classical.choice and Quot.sound. [Layer](checks/ArrivalLayer.lean), physical, stack, menu and head regressions compiled and replayed. Layer checks include 64 independently generated triples, ten order comparisons and the empty suffix.

## Binary stacks and tapes

21 December 2026 · [Blocks 1351–1363](https://github.com/david-arruga/atl-lean-formalization/tree/26c971a971b72a2ea50a8eaf0e908b5f3fd6e1bd) · [Forward translation](docs/arrival-wire.md)

| Block | Checked result |
|---|---|
| 1351 | [ArrivalStackModel](ATL/Encoding/ArrivalStackModel.lean) restricts observations and stack operations. |
| 1352 | [ArrivalStackRule](ATL/Encoding/ArrivalStackRule.lean) gives the fixed top-symbol transition table. |
| 1353 | [ArrivalStackEncoding](ATL/Encoding/ArrivalStackEncoding.lean) represents every live unary counter and scratch word explicitly. |
| 1354 | [ArrivalStackScan](ATL/Encoding/ArrivalStackScan.lean) simulates one internal scanner tick. |
| 1355 | [ArrivalStackSimulation](ATL/Encoding/ArrivalStackSimulation.lean) preserves the full controller and completion observations. |
| 1356 | [ArrivalStackRow](ATL/Encoding/ArrivalStackRow.lean) proves exact time and complete scratch restoration for a generated row. |
| 1357 | [ArrivalStackDriver](ATL/Encoding/ArrivalStackDriver.lean) compares the bounded drivers even on malformed private caches. |
| 1358 | [ArrivalStackWriter](ATL/Encoding/ArrivalStackWriter.lean) uses the stack rule to emit the same shared word. |
| 1359 | [ArrivalStackTape](ATL/Encoding/ArrivalStackTape.lean) implements one binary stack operation by two local head motions. |
| 1360 | [ArrivalStackParallel](ATL/Encoding/ArrivalStackParallel.lean) executes the fifteen operations in synchronous phases. |
| 1361 | [ArrivalStackTicks](ATL/Encoding/ArrivalStackTicks.lean) proves exact doubling of the first halt. |
| 1362 | [ArrivalStackBatch](ATL/Encoding/ArrivalStackBatch.lean) constructs a sequence of first-halting calls with threaded output. |
| 1363 | [ArrivalStackUnique](ATL/Encoding/ArrivalStackUnique.lean) proves uniqueness and the physical menu-time bound. |

[Binary stacks and tapes](docs/arrival-wire.md#binary-stacks-and-tapes) realize the menu controller by top-symbol tests and one push, pop or hold per stack. A fixed fifteen-tape implementation takes two ticks per stack transition. First-halting times for the menu calls total at most 204N³+2N. This excludes the caller and does not settle either full translation time. Scope unchanged.

Lean 4.33.1 completed 1,508 jobs with 13 pre-existing warnings. After excluding an obsolete build artifact from a renamed module, isolated kernel replay matched all 1,506 modules. Audit.lean ran 6,329 distinct queries. The repository dependency walk reached 49,301 declarations from 43,171 roots with only propext, Classical.choice and Quot.sound. [Stack](checks/ArrivalStack.lean), [tape](checks/ArrivalPhysical.lean), menu, head, framed scan and generation checks compiled and replayed. The new sweeps include 508 cache and width pairs and 1,020 primitive stack operations.

## Menu execution

21 December 2026 · [Blocks 1339–1350](https://github.com/david-arruga/atl-lean-formalization/tree/b9ed72288e73ff48590c1420926c6d1d10619b27) · [Forward translation](docs/arrival-wire.md)

| Block | Checked result |
|---|---|
| 1339 | [ArrivalMenuControl](ATL/Encoding/ArrivalMenuControl.lean) invokes the restoring scan without a precomputed stopping time. |
| 1340 | [ArrivalMenuFlush](ATL/Encoding/ArrivalMenuFlush.lean) restores tag order and emits the count and selected fields. |
| 1341 | [ArrivalMenuProposal](ATL/Encoding/ArrivalMenuProposal.lean) charges one action through the next dispatch. |
| 1342 | [ArrivalMenuGroup](ATL/Encoding/ArrivalMenuGroup.lean) executes all actions of one player and resets the index. |
| 1343 | [ArrivalMenuRow](ATL/Encoding/ArrivalMenuRow.lean) consumes the original unary menu fields and produces the listed groups. |
| 1344 | [ArrivalMenuEndpoint](ATL/Encoding/ArrivalMenuEndpoint.lean) links a complete run after the labels to the framed row. |
| 1345 | [ArrivalMenuClock](ATL/Encoding/ArrivalMenuClock.lean) bounds an executable stopping test from the two input words. |
| 1346 | [ArrivalMenuDirectory](ATL/Encoding/ArrivalMenuDirectory.lean) threads output through every prepared row. |
| 1347 | [ArrivalMenuWriter](ATL/Encoding/ArrivalMenuWriter.lean) proves byte agreement and the global simulation budget. |
| 1348 | [ArrivalMenuTime](ATL/Encoding/ArrivalMenuTime.lean) identifies the first halt and proves a matching traversal lower bound. |
| 1349 | [ArrivalMenuAggregate](ATL/Encoding/ArrivalMenuAggregate.lean) sums first-completion times and proves sharpness on the diagonal. |
| 1350 | [ArrivalMenuTranslation](ATL/Encoding/ArrivalMenuTranslation.lean) returns the pointed semantic guarantee together with the menu bound. |

[Menu execution](docs/arrival-wire.md#menu-execution) derives proposal loops from dense unary menus and returns the shared word exactly. Over all rows, first-completion times sum to at most 102N³+N local transitions. The diagonal reaches cubic order. Functional preparation and the other costs outside the menu control remain pending. Scope unchanged.

Lean 4.33.1 completed 1,495 jobs with 13 pre-existing warnings. Replay matched all 1,493 modules. Audit.lean ran 6,289 distinct queries. The repository dependency walk reached 48,729 declarations from 42,599 roots with only propext, Classical.choice and Quot.sound. All 17 focused regressions compiled and replayed. [Menu checks](checks/ArrivalMenu.lean) cover 135 menu and offset pairs, 32 rotating or diagonal cases, malformed variants and a hand-computed output with two hits followed by a miss.

## Restoring scan

21 December 2026 · [Blocks 1332–1338](https://github.com/david-arruga/atl-lean-formalization/tree/43415192945cf90e31295bff0633c7974da06fe0) · [Forward translation](docs/arrival-wire.md)

| Block | Checked result |
|---|---|
| 1332 | [ArrivalHeadQuery](ATL/Encoding/ArrivalHeadQuery.lean) compares a proposal during a left-to-right pass and bounds mark transfers. |
| 1333 | [ArrivalHeadMachine](ATL/Encoding/ArrivalHeadMachine.lean) defines the local transitions and proves the return motion. |
| 1334 | [ArrivalHeadPhases](ATL/Encoding/ArrivalHeadPhases.lean) times each phase, including width and query restoration. |
| 1335 | [ArrivalHeadFrame](ATL/Encoding/ArrivalHeadFrame.lean) charges a complete record with arbitrary preceding and following data. |
| 1336 | [ArrivalHeadPass](ATL/Encoding/ArrivalHeadPass.lean) proves ordered output and restores the entire row. |
| 1337 | [ArrivalHeadFinish](ATL/Encoding/ArrivalHeadFinish.lean) identifies the first completion tick. |
| 1338 | [ArrivalHeadProbe](ATL/Encoding/ArrivalHeadProbe.lean) connects the run to the earlier probe on actual generated caches. |

The [restoring scan](docs/arrival-wire.md#restoring-scan) returns the cache and all unary query registers at first completion. The previous tag selection is preserved in order, even after a mismatch. Each nonempty cache needs at most seven times the previous traversal charge in local stack transitions. Full execution in both directions remains open. Scope unchanged.

Lean 4.33.1 completed 1,483 jobs with 13 pre-existing warnings. Replay matched all 1,481 ATL modules. Audit.lean ran 6,247 distinct queries. The repository dependency walk reached 48,360 declarations from 42,230 roots with only propext, Classical.choice and Quot.sound. [Head checks](checks/ArrivalHead.lean) passed compilation and replay on 1,920 independent comparisons, three edge cases and 30 power-of-two boundary scans. The seven earlier arrival regressions also compiled and replayed.

## Prepared translation

21 December 2026 · [Blocks 1324–1331](https://github.com/david-arruga/atl-lean-formalization/tree/d7eef2fd89562c30b5c61842002a44cf43649903) · [Forward translation](docs/arrival-wire.md)

| Block | Checked result |
|---|---|
| 1324 | [ArrivalGenerate](ATL/Encoding/ArrivalGenerate.lean) builds unary profile words and charges intermediate suffix layers. |
| 1325 | [ArrivalCut](ATL/Encoding/ArrivalCut.lean) takes one destination field per generated word with an exact remainder. |
| 1326 | [ArrivalPrepare](ATL/Encoding/ArrivalPrepare.lean) recovers the prepared rows and counts target states from the generated words. |
| 1327 | [ArrivalReuse](ATL/Encoding/ArrivalReuse.lean) feeds the same words to the framed dictionary scans and preserves the output. |
| 1328 | [ArrivalPreparationCost](ATL/Encoding/ArrivalPreparationCost.lean) reserves cubic layer bits, quadratic record counts and linear successor copying. |
| 1329 | [ArrivalPreparedEndpoint](ATL/Encoding/ArrivalPreparedEndpoint.lean) combines the preparation and traversal charges on all words. |
| 1330 | [ArrivalScanLower](ATL/Encoding/ArrivalScanLower.lean) proves a traversal lower bound of k²m and specializes it to the diagonal. |
| 1331 | [ArrivalTranslation](ATL/Encoding/ArrivalTranslation.lean) joins rejection, global bisimulation, initial state, answer and sharp event bounds. |

[Prepared translation](docs/arrival-wire.md#prepared-translation) reuses the generated profiles to cut the input and write the shared ATS. Acceptance recovers the exact pointed structure, global coverage and query answer. The enlarged event sum is at most 30(N+1)³. The diagonal family attains cubic order for this schedule. Execution costs in both directions and the precise comparison with LMO08 remain open. Scope unchanged.

Lean 4.33.1 completed 1,476 jobs with the same 13 warnings. Replay matched all 1,474 modules. The full Audit.lean run through 1329 included 6,214 axiom queries. All 6,223 final queries, including the nine added in 1330–1331, also ran together from the imports and print commands. The [repository dependency walk](checks/KernelDependencies.lean) visited 48,042 declarations from 41,912 roots. A separate walk of types, bodies and constructors without the explicit recursor rules visited 48,040. Both found only propext, Classical.choice and Quot.sound. All 15 targeted regressions compiled and passed replay. [Generation](checks/ArrivalGenerate.lean) checks 81 four-player menus, 64 one-profile games, 32 rotating or diagonal games, 8,001 word splits and eight missing tables with up to 4,096 players. [Framed scans](checks/ArrivalTape.lean) also verify the new counters on all 729 three-state tables.

The [library revision](https://github.com/david-arruga/atl-lean-formalization/commit/b7f7c4853d15c2761168657b3d4daa9a3e67cb92) and [final early-rejection check](https://github.com/david-arruga/atl-lean-formalization/commit/d7eef2fd89562c30b5c61842002a44cf43649903) differ only in checks/ArrivalGenerate.lean. That regression was compiled and replayed again after the addition.

## Serialized row cache

21 December 2026 · [Blocks 1313–1323](https://github.com/david-arruga/atl-lean-formalization/tree/2f9ac2d2edbff294a85df42f41f09b90592761b6) · [Forward translation](docs/arrival-wire.md)

| Block | Checked result |
|---|---|
| 1313 | [ArrivalTags](ATL/Encoding/ArrivalTags.lean) uses a growing binary counter even at the last exclusive endpoint. |
| 1314 | [ArrivalTaggedMenu](ATL/Encoding/ArrivalTaggedMenu.lean) selects the same identifier fields through unary coordinate comparisons. |
| 1315 | [ArrivalTaggedRows](ATL/Encoding/ArrivalTaggedRows.lean) threads the counter through the complete dictionary. |
| 1316 | [ArrivalTaggedEndpoint](ATL/Encoding/ArrivalTaggedEndpoint.lean) counts all tag bits and carry visits and recovers the shared word. |
| 1317 | [ArrivalActive](ATL/Encoding/ArrivalActive.lean) bounds the number of players by the sum of local nontrivial menu counts under distributed participation. |
| 1318 | [ArrivalActiveSize](ATL/Encoding/ArrivalActiveSize.lean) derives k+q ≤ m and bounds the player count times the target width. |
| 1319 | [ArrivalActiveCube](ATL/Encoding/ArrivalActiveCube.lean) proves a uniform expanded size bound under this hypothesis and separates it from simultaneous participation. |
| 1320 | [ArrivalTape](ATL/Encoding/ArrivalTape.lean) frames action words with their lengths and proves the scan preserves any suffix. |
| 1321 | [ArrivalTapeRow](ATL/Encoding/ArrivalTapeRow.lean) charges every traversal of the row, including misses. |
| 1322 | [ArrivalTapeDirectory](ATL/Encoding/ArrivalTapeDirectory.lean) sums the framed bits and traversal costs over all states. |
| 1323 | [ArrivalTapeEndpoint](ATL/Encoding/ArrivalTapeEndpoint.lean) proves agreement, recovery and a combined event bound on all inputs. |

[Serialized row cache](docs/arrival-wire.md#serialized-row-cache) preserves the shared word and bounds selected validation, generation, cache traversal and emission events by 25(N+1)³. With at least two actions per player somewhere, even the expanded word fits 24N³ bits. The extra hypothesis is sufficient and allows different states for different players. Machine time remains open in both directions. Scope unchanged.

Lean 4.33.1 completed 1,468 jobs with the same 13 warnings. Replay matched all 1,466 modules. Audit.lean completed 6,196 distinct axiom queries. An independent kernel dependency traversal visited 47,820 declarations from 41,692 roots and found only propext, Classical.choice and Quot.sound. [Tag intervals](checks/ArrivalTags.lean), [distributed menus](checks/ArrivalActive.lean) and [serialized scans](checks/ArrivalTape.lean) compiled and passed replay. The 729 unequal-menu tables each need 62 framed bits and 345 traversal events.

## Validated slices

21 December 2026 · [Blocks 1300–1312](https://github.com/david-arruga/atl-lean-formalization/tree/dba03f204403fecdf5b9e29d8604fa748ac69cdf) · [Forward translation](docs/arrival-wire.md)

| Block | Checked result |
|---|---|
| 1300 | [ArrivalCursor](ATL/Encoding/ArrivalCursor.lean) reads a coordinate through all earlier positions, including on misses. |
| 1301 | [ArrivalCache](ATL/Encoding/ArrivalCache.lean) reuses one list of profiles for all proposals at a state. |
| 1302 | [ArrivalCachedWriter](ATL/Encoding/ArrivalCachedWriter.lean) assembles both directories from the same batches. |
| 1303 | [ArrivalCachedCost](ATL/Encoding/ArrivalCachedCost.lean) bounds generated cells and reads and preserves the binary answer. |
| 1304 | [ArrivalSlices](ATL/Encoding/ArrivalSlices.lean) uses the validated menu and consumes exact raw successor blocks and query suffix. |
| 1305 | [ArrivalReferenceBits](ATL/Encoding/ArrivalReferenceBits.lean) proves equality of the copied fields with the reference directory. |
| 1306 | [ArrivalDictionary](ATL/Encoding/ArrivalDictionary.lean) carries the first available identifier across rows. |
| 1307 | [ArrivalAssemble](ATL/Encoding/ArrivalAssemble.lean) recombines the header, references, dictionary and query. |
| 1308 | [ArrivalEndpoint](ATL/Encoding/ArrivalEndpoint.lean) links all-word costs to rejection, semantics, pointed coverage and the Boolean result. |
| 1309 | [ArrivalActionBits](ATL/Encoding/ArrivalActionBits.lean) compares unary indices with early mismatch and charges the exact prefix. |
| 1310 | [ArrivalBitScan](ATL/Encoding/ArrivalBitScan.lean) bounds the materialized payload and the bits read per proposal. |
| 1311 | [ArrivalBitRows](ATL/Encoding/ArrivalBitRows.lean) preserves every row and adds the individual charges. |
| 1312 | [ArrivalBitEndpoint](ATL/Encoding/ArrivalBitEndpoint.lean) bounds written and inspected action bits on all inputs. |

[Validated slices](docs/arrival-wire.md#validated-slices) supply transition references without typed lookups or a reconstructed formula. The cached writer uses at most (k+1)m generated profile cells. The unary refinement writes at most N² action bits and inspects at most N³. Machine time remains open in both directions. Scope unchanged.

Lean 4.33.1 completed 1,457 jobs with the same 13 warnings. Replay matched all 1,455 modules. Audit.lean completed 6,155 distinct axiom queries. An independent kernel dependency traversal visited 47,526 declarations from 41,401 roots and found only propext, Classical.choice and Quot.sound. [ArrivalSlices](checks/ArrivalSlices.lean) compiled and passed replay with all 729 six-entry tables on three states, 8,191 short words, 64 singleton profiles, 17 diagonal cases and 5,491 unary comparison triples.

## Forward ATS translation

21 December 2026 · [Blocks 1287–1299](https://github.com/david-arruga/atl-lean-formalization/tree/e9b6ca159e2ff12dcb4d216903300f80d594a6c2) · [Size conventions and proof boundaries](docs/arrival-wire.md)

Main at [c2d16750](https://github.com/david-arruga/atl-lean-formalization/commit/c2d16750b56ae0d420f4d8c954af232c62de0331) changed eight documentation files after the previous Lean snapshot. The scratch checkout had no prior local changes.

| Block | Checked result |
|---|---|
| 1287 | [ArrivalBudget](ATL/Model/ArrivalBudget.lean) separates fixed and variable signatures, dictionary and expanded counts and the hit-only estimate. |
| 1288 | [ArrivalNumber](ATL/Model/ArrivalNumber.lean) proves uniqueness and both inverses of copy numbering. |
| 1289 | [ArrivalRows](ATL/Encoding/ArrivalRows.lean) materializes reduced menus with the exact singleton law. |
| 1290 | [ArrivalCorrect](ATL/Encoding/ArrivalCorrect.lean) proves global alternating bisimulation, initial agreement and truth for the listed system. |
| 1291 | [ArrivalMass](ATL/Encoding/ArrivalMass.lean) identifies extensional size and proves the signature floor for any valid listed target. |
| 1292 | [ArrivalWire](ATL/Encoding/ArrivalWire.lean) handles rejection, answer preservation and the fixed-player bit bound. |
| 1293 | [ArrivalSeparation](ATL/Encoding/ArrivalSeparation.lean) disproves uniform cubic expanded length for arbitrary thresholds. |
| 1294 | [ArrivalShared](ATL/Encoding/ArrivalShared.lean) parses a self-contained dictionary and expands to the same listed source. |
| 1295 | [ArrivalSharedSize](ATL/Encoding/ArrivalSharedSize.lean) bounds the complete shared word by 9N³. |
| 1296 | [ArrivalOffset](ATL/Encoding/ArrivalOffset.lean) identifies starts and hit positions via prefix sums and mixed-radix ranks. |
| 1297 | [ArrivalScan](ATL/Encoding/ArrivalScan.lean) implements a proposal by consecutive identifiers and counts all candidates. |
| 1298 | [ArrivalWriter](ATL/Encoding/ArrivalWriter.lean) replaces identifier searches and preserves shared bytes. |
| 1299 | [ArrivalEvents](ATL/Encoding/ArrivalEvents.lean) bounds tests by Nm and repeated profile construction by 2N³ cells. |

Lean 4.33.1 built 1,444 jobs with 13 pre-existing warnings. Kernel replay matched all 1,442 modules. [Arrival](checks/Arrival.lean), [forward words](checks/ArrivalWire.lean), ListedSets, ListedProfiles, ListedATS, ListedShort, ListedPick, ListedRequests, ListedRadix and ListedStateDigits passed compilation and replay. The full Audit.lean run included the first 51 new queries. All 6,095 distinct axiom queries, including the final 22 additions, also ran together from the imports and print commands. A separate traversal of checked types, bodies and constructors reached 47,172 declarations from 41,051 roots. Only propext, Classical.choice and Quot.sound appeared.

The independent next-step oracle covers 256 two-state tables times four coalition masks. Each trial also checks size, reconstruction, truncation and surplus rejection. Further sweeps cover nine small diagonal games, nine one-profile inputs, 256 direct writes and five larger diagonal scans. Repeated evaluation of the reference definitions became costly as arity grew. The committed regression limits that comparison to nine players. This is a test-design decision, with no restriction on the proofs. No machine-time claim or catalogue status changed.

## Extensional ATS size

20 December 2026 · [Blocks 1280–1286](https://github.com/david-arruga/atl-lean-formalization/tree/2cb5319ff1f19c78350c0e5328952985b1fe5a27) · [Set size and encoding](docs/listed-ats.md#extensional-ats-size)

| Block | Checked result |
|---|---|
| 1280 | [ListedSetMenu](ATL/Encoding/ListedSetMenu.lean) counts distinct states and distinct moves independently of list order. |
| 1281 | [ListedSetRows](ATL/Encoding/ListedSetRows.lean) normalizes menus and preserves the singleton-intersection condition in both directions. |
| 1282 | [ListedSetBisimulation](ATL/Encoding/ListedSetBisimulation.lean) matches coalitions and complementary responses and transfers every classical ATL formula. |
| 1283 | [ListedSetSize](ATL/Encoding/ListedSetSize.lean) separates structural bits, labels and query and bounds structural length. |
| 1284 | [ListedSetOutput](ATL/Encoding/ListedSetOutput.lean) relates input length, table size and output length to the extensional measure. |
| 1285 | [ListedSetRepetition](ATL/Encoding/ListedSetRepetition.lean) exhibits valid families of size two with unbounded raw length or transition counts. |
| 1286 | [ListedSetEndpoint](ATL/Encoding/ListedSetEndpoint.lean) connects normalized input to the binary compiler, original query and separate event bounds. |

Lean 4.33.1 completed 1,431 build jobs with 13 unchanged warnings. Kernel replay matched all 1,429 modules. The [set](checks/ListedSets.lean), [selection](checks/ListedPick.lean), [state comparison](checks/ListedStateDigits.lean), [grid](checks/ListedATS.lean), [short input](checks/ListedShort.lean), [request](checks/ListedRequests.lean), [profile](checks/ListedProfiles.lean) and [radix](checks/ListedRadix.lean) regressions compiled and passed replay. Executable sweeps included 2,401 ordered quadruples of proposals, 289 repetition cases and 1,048,575 short words. All 6,022 distinct axiom queries ran, including 47 new results. The dependency traversal visited 46,916 declarations from 40,796 roots and found only propext, Classical.choice and Quot.sound.

## ATS proposal selection

20 December 2026 · [Blocks 1273–1279](https://github.com/david-arruga/atl-lean-formalization/tree/b0ce84fafdc8734bd19bf9ec3ebcdc42077d5bab) · [Proposal selection](docs/listed-ats.md#proposal-selection)

| Block | Checked result |
|---|---|
| 1273 | [ListedPickRegister](ATL/Encoding/ListedPickRegister.lean) detects zero by the outgoing borrow and counts partial countdowns. |
| 1274 | [ListedPickCharge](ATL/Encoding/ListedPickCharge.lean) recovers the selected proposal and inspections and charges register construction. |
| 1275 | [ListedPickWalk](ATL/Encoding/ListedPickWalk.lean) sums the costs of actual cursor actions independently of request tags. |
| 1276 | [ListedPickMirror](ATL/Encoding/ListedPickMirror.lean) pairs complete profiles by reversing each local index. |
| 1277 | [ListedPickSource](ATL/Encoding/ListedPickSource.lean) bounds the aggregate using the number of menu entries beyond the first per player. |
| 1278 | [ListedPickBudget](ATL/Encoding/ListedPickBudget.lean) applies the same reservation to both compiler modes. |
| 1279 | [ListedPickWitness](ATL/Encoding/ListedPickWitness.lean) proves exactness on the one-state family with one action per player. |

Lean 4.33.1 completed 1,424 build jobs with 13 unchanged warnings. Kernel replay matched all 1,422 modules. The [selection](checks/ListedPick.lean), [state comparison](checks/ListedStateDigits.lean), [grid](checks/ListedATS.lean), [short input](checks/ListedShort.lean), [request](checks/ListedRequests.lean), [profile](checks/ListedProfiles.lean) and [radix](checks/ListedRadix.lean) regressions compiled and passed replay. Executable sweeps included 8,580 length and index pairs, 24 additional boundary trials and 1,048,575 short words. All 5,975 distinct axiom queries ran, including 36 new results. The dependency traversal visited 46,819 declarations from 40,700 roots and found only propext, Classical.choice and Quot.sound.

## ATS state comparison

20 December 2026 · [Blocks 1267–1272](https://github.com/david-arruga/atl-lean-formalization/tree/008819c0f82c4301318bc476d06391befab1f497) · [State identifier comparisons](docs/listed-ats.md#state-identifier-comparisons)

| Block | Checked result |
|---|---|
| 1267 | [ListedStateDigits](ATL/Encoding/ListedStateDigits.lean) compares the two canonical fields up to the first unequal digit. |
| 1268 | [ListedStateProbe](ATL/Encoding/ListedStateProbe.lean) separates suffix hits from list inspections and covers empty proposals. |
| 1269 | [ListedStateScan](ATL/Encoding/ListedStateScan.lean) recovers the unique successor and both components of the original resolver. |
| 1270 | [ListedStateRows](ATL/Encoding/ListedStateRows.lean) bounds the comparison work of the row writer for arbitrary request tags. |
| 1271 | [ListedStateMass](ATL/Encoding/ListedStateMass.lean) sums row weights against the encoded payload for decoded and valid sources. |
| 1272 | [ListedStateBudget](ATL/Encoding/ListedStateBudget.lean) adds a common reservation to both modes and preserves their strict comparison. |

Lean 4.33.1 completed 1,417 build jobs with 13 existing warnings. Kernel replay matched all 1,415 modules. The [state comparison](checks/ListedStateDigits.lean), [grid](checks/ListedATS.lean), [short input](checks/ListedShort.lean), [request](checks/ListedRequests.lean), [profile](checks/ListedProfiles.lean) and [radix](checks/ListedRadix.lean) regressions compiled and passed replay. Executable sweeps included 93,665 identifier pairs, 14,641 pairs of proposals and 1,048,575 short words. All 5,939 distinct axiom queries ran, including 37 new results. The dependency traversal visited 46,710 declarations from 40,604 roots and found only propext, Classical.choice and Quot.sound.

## ATS menu cursor

19 December 2026 · [Blocks 1259–1266](https://github.com/david-arruga/atl-lean-formalization/tree/718e2957e59f475141ea32b28e82eb3f2897f5ad) · [Reader, counts and checks](docs/listed-ats.md#shared-menu-cursor)

| Block | Checked result |
|---|---|
| 1259 | [RadixExpand](ATL/Encoding/ListedRadixExpand.lean) builds ordered action blocks and unary headers by countdown. |
| 1260 | [RadixCursor](ATL/Encoding/ListedRadixCursor.lean) reads the players in order and shares each measured size. |
| 1261 | [RadixFold](ATL/Encoding/ListedRadixFold.lean) recovers the product, headers and ordered logs of the reference row. |
| 1262 | [RadixBorrow](ATL/Encoding/ListedRadixBorrow.lean) equates the digit visits of counting up and counting down. |
| 1263 | [RadixRegister](ATL/Encoding/ListedRadixRegister.lean) connects binary registers to both countdowns and bounds widths. |
| 1264 | [RadixCharge](ATL/Encoding/ListedRadixCharge.lean) bounds the menu operations across all states. |
| 1265 | [RadixBudget](ATL/Encoding/ListedRadixBudget.lean) replaces the vector and option charges in both schedule bounds. |
| 1266 | [RadixForward](ATL/Encoding/ListedRadixForward.lean) compares nested size projections with one pass over the players. |

Lean 4.33.1 completed 1,411 build jobs with 13 unchanged warnings. Kernel replay matched all 1,409 expected modules. The [grid](checks/ListedATS.lean), [short input](checks/ListedShort.lean), [request](checks/ListedRequests.lean), [profile](checks/ListedProfiles.lean) and [radix](checks/ListedRadix.lean) checks compiled and passed replay. Executable sweeps covered 1,048,575 short words, request family parameters 0 through 10, 216 menu triples, one-profile games with 1 through 128 players and binary countdowns from 0 through 257. All 5,902 distinct axiom queries ran, including 51 new public results. The dependency traversal visited 46,591 declarations from 40,485 roots and found only propext, Classical.choice and Quot.sound.

## ATS profile traversal

19 December 2026 · [Blocks 1251–1258](https://github.com/david-arruga/atl-lean-formalization/tree/9e78c404d8bbd6db22b58bacfa575bf6dd529ce7) · [Representation, bounds and tests](docs/listed-ats.md#explicit-profile-traversal)

| Block | Checked result |
|---|---|
| 1251 | Encode profiles as ordered action lists and count indexed seeks, including one-past failure. |
| 1252 | Enumerate by suffix extension and prove order, coverage, uniqueness and construction counts. |
| 1253 | Compare repeated head seeks with one cursor pass. |
| 1254 | Preserve selected proposals, row reports and logs and use the cursor in both directory modes. |
| 1255 | Relate action nodes to profile cells and aggregate visits over all rows. |
| 1256 | Recover the counts from a receipt, including semantic rejection and syntax failure. |
| 1257 | Extend both budgets and preserve the comparison between schedules. |
| 1258 | Exhibit valid linear-size games with one profile and quadratic restarting. |

The counterexample applies to restarting the explicit list traversal. The theorem makes no native-time claim. REP-004 remains partial. No catalogue status changed.

Lean 4.33.1 completed 1,403 build jobs with 13 unchanged warnings. Kernel replay matched all 1,401 expected modules. The [grid](checks/ListedATS.lean), [short input](checks/ListedShort.lean), [request](checks/ListedRequests.lean) and [profile](checks/ListedProfiles.lean) checks compiled and passed replay. Executable sweeps covered 1,048,575 short words, request family parameters 0 through 10, 216 menu triples and one-profile games with 1 through 128 players without discrepancies. All 5,851 distinct axiom queries ran, including 54 new public results. The dependency traversal visited 46,339 declarations from 40,237 roots and found only propext, Classical.choice and Quot.sound.

## ATS lookup schedules

19 December 2026 · [Blocks 1241–1250](https://github.com/david-arruga/atl-lean-formalization/tree/eb99b7a11f943270297bc82bc0d9c94374664909) · [Schedules, reservations and tests](docs/listed-ats.md#compiler-lookup-schedules)

| Block | Checked result |
|---|---|
| 1241 | Record ordered lookups during profile selection and preserve failed evaluations. |
| 1242 | Count width reads for generation and serialization and preserve the original profile order. |
| 1243 | Recover row reports with one label read, one measurement sweep and one sweep per profile. |
| 1244 | Implement both the direct and buffered schedules and recover the same batch. |
| 1245 | Compute exact counts and identify the buffered internal sequence with the direct external sequence. |
| 1246 | Prove all generated coordinates valid and compute the exact flat bill. |
| 1247 | Recover the full previous compiler receipt and characterize empty traces on syntax errors. |
| 1248 | Bound request counts in input bits and tighten the estimate for valid inputs. |
| 1249 | Apply the supplied-request theorem and include separate vector reservations for both modes. |
| 1250 | Prove the comparison criterion and exhibit opposite outcomes within one family. |

These are source schedules. Physical storage, instrumentation overhead and native time remain separate. REP-004 stays partial. No catalogue status changed.

Lean 4.33.1 completed 1,395 build jobs with 13 unchanged warnings. Kernel replay matched all 1,393 expected modules. The [grid](checks/ListedATS.lean), [short input](checks/ListedShort.lean) and [request](checks/ListedRequests.lean) checks compiled and passed replay. Executable sweeps checked 1,048,575 short words and the ordered traces for family parameters 0 through 10 without discrepancies. All 5,797 distinct axiom queries ran, including 62 new public results. The dependency traversal visited 46,012 declarations from 39,911 roots and found only propext, Classical.choice and Quot.sound.

## ATS directory access

19 December 2026 · [Blocks 1232–1240](https://github.com/david-arruga/atl-lean-formalization/tree/533ffb0e2bf4c958b9f3dc659805cb71a24226a6) · [Layout, reservations and tests](docs/listed-ats.md#directory-access)

| Block | Checked result |
|---|---|
| 1232 | Append array entries, preserve old cells and implement the nested packed reader. |
| 1233 | Lay out menu blocks and state bases without aliasing. |
| 1234 | Recover every state and menu and characterize all invalid raw coordinates. |
| 1235 | Compute fixed-width sums and retain the final carry. |
| 1236 | Prove two-probe reads with bounded addresses and agreement with direct lookup. |
| 1237 | Use the flat image for row processing and recover the original receipt on all words. |
| 1238 | Count completed menu slots exactly when the last row fails. |
| 1239 | Bound address increments, construction reservations and supplied requests. |
| 1240 | Combine the construction subtotal with the cached estimate and a separate request term. |

The construction subtotal excludes the actual sequence of compiler requests. REP-004 remains partial. No catalogue status changed.

Lean 4.33.1 completed 1,385 build jobs with 13 unchanged warnings. Kernel replay matched all 1,383 expected modules. The [grid](checks/ListedATS.lean), [short input](checks/ListedShort.lean) and [directory](checks/ListedDirectory.lean) checks compiled and passed replay. Executable sweeps covered 1,048,575 short words, 28,900 coordinates across 289 shapes and 87,381 pairs of adder operands without discrepancies. All 5,735 distinct axiom queries ran, including 59 new public results. The dependency traversal visited 45,696 declarations from 39,611 roots and found only propext, Classical.choice and Quot.sound.

## ATS header preparation

19 December 2026 · [Blocks 1224–1231](https://github.com/david-arruga/atl-lean-formalization/tree/ea06970cba004dc5d9f6a8e875f271d7c73c4e20) · [Reader, counts and checks](docs/listed-ats.md#unary-header-preparation)

| Block | Checked result |
|---|---|
| 1224 | Prove minimal binary counters and exact amortized carry visits. |
| 1225 | Reuse the pre-increment digits for the inclusive limit and minimum positive width. |
| 1226 | Read terminated, zero and truncated headers with charges retained. |
| 1227 | Compose prepared headers and preserve prior costs on failure. |
| 1228 | Share the state reader across destinations and the atom reader across the formula. |
| 1229 | Recover the complete original receipt and bound extra preparation events. |
| 1230 | Prove exact signature charges for arbitrary suffixes and failed third fields. |
| 1231 | Compare old and cached reservations and bound the typed counter width. |

The combined estimates count source events and reserved digit positions. REP-004 remains partial. No catalogue status changed.

Lean 4.33.1 completed 1,376 build jobs with 13 unchanged warnings. Kernel replay matched all 1,374 expected modules. The [grid](checks/ListedATS.lean), [short input](checks/ListedShort.lean) and [header](checks/ListedHeaders.lean) checks compiled and passed replay. The executable checks found zero mismatches on 1,048,575 short words and tested terminated and unterminated headers from 0 through 1,025. All 5,676 distinct axiom queries ran, including 52 new public results. The dependency traversal visited 45,413 declarations from 39,332 roots and found only propext, Classical.choice and Quot.sound.

## ATS index arithmetic

19 December 2026 · [Blocks 1216–1223](https://github.com/david-arruga/atl-lean-formalization/tree/357dbb7a5489994bd4241ab1c925055e8964c93f) · [Reader, counts and checks](docs/listed-ats.md#index-arithmetic)

| Block | Checked result |
|---|---|
| 1216 | Bound doubles and sums at every prefix and prove the digit representation. |
| 1217 | Prepare the inclusive limit and compare low digits first with exact pair counts. |
| 1218 | Recover readIndex with the same suffix and install the reader in Local.idx. |
| 1219 | Bound aggregate index cells by extracted source bits on all paths. |
| 1220 | Instrument accumulator and limit preparation and relate the five counts to complete fields. |
| 1221 | Bound register widths and reserve digit work across the compiler. |
| 1222 | Implement explicit shifts, carry detection, borrow propagation and low-digit extraction. |
| 1223 | Prove fixed-register acceptance, exact sweep counts and coverage by the field reservation. |

The combined estimates count source events and reserved digit positions. REP-004 remains partial. No catalogue status changed.

Lean 4.33.1 completed 1,368 build jobs with 13 unchanged warnings. Kernel replay matched all 1,366 expected modules. The [grid](checks/ListedATS.lean), [short input](checks/ListedShort.lean) and [arithmetic](checks/ListedArithmetic.lean) checks compiled and passed replay. Executable sweeps found zero mismatches on 1,048,575 short words and 88,154 index cases. All 5,624 distinct axiom queries ran, including 65 new public results. The dependency traversal visited 45,103 declarations from 39,027 roots and found only propext, Classical.choice and Quot.sound.

## ATS local reading costs

18 December 2026 · [Blocks 1210–1215](https://github.com/david-arruga/atl-lean-formalization/tree/e46b9ab11350e840417565f7572e5853f399b484) · [Accounting and tests](docs/listed-ats.md#local-reader-work)

| Block | Checked result |
|---|---|
| 1210 | Charge prefix construction, index scans and label copying, including complete invalid indices. |
| 1211 | Bound retained heads, constructed cells and optional length checks for repeated fields. |
| 1212 | Compose nested proposals, menus, rows and directories with a frame bound. |
| 1213 | Include formula indices, recover the original report and bound the combined total on arbitrary words. |
| 1214 | Compute exact counts for any list of valid indices followed by an unreadable index, and for successful lists. |
| 1215 | Prove copy and staging invariants on all inputs and equality of staging and construction after any complete frame. |

REP-004 remains partial. The [cost boundary](docs/listed-ats.md#what-the-counts-exclude) records the remaining machine operations. No catalogue status changed.

Verification completed on 19 December 2026. Lean 4.33.1 completed 1,360 build jobs with 13 unchanged warnings. Kernel replay matched all 1,358 expected modules. The [grid regression](checks/ListedATS.lean) and [short input sweep](checks/ListedShort.lean) compiled and passed replay. The executable sweep found zero mismatches on 1,048,575 words. All 5,559 distinct axiom queries ran, including 40 new public results. The dependency traversal visited 44,796 declarations from 38,722 roots and found only propext, Classical.choice and Quot.sound.

## ATS source traversal

18 December 2026 · [Blocks 1203–1209](https://github.com/david-arruga/atl-lean-formalization/tree/77e7e4a1b5a91076ddbd8ccbfcaf548bd3ad0927) · [Accounting and tests](docs/listed-ats.md#source-traversal)

| Block | Checked result |
|---|---|
| 1203 | Count source bits pulled by unary and bounded prefix readers. Recover the previous field results and attempts. |
| 1204 | Compose list, menu, row and frame reads with counters retained on failure. |
| 1205 | Replace the suffix length guard with bounded mask reads and preserve the syntax pass for arbitrary fuel. |
| 1206 | Count completed directories exactly for every suffix of a complete frame. |
| 1207 | Recover the original compiler output and meter, with one source bit pulled per input bit on decoded words. |
| 1208 | Bound packed slots by source bits and replace the old directory term. Prove the malformed and all-input bounds. |
| 1209 | Prove quadratic guard traversal and linear source extraction for nested strategic G formulas. |

The old compiler remains a reference. Pull.compile is the refined entry point. REP-004 remains partial because these event counts omit local operations and machine costs. The scope and inventory are unchanged.

Lean 4.33.1 completed 1,354 build jobs with 13 unchanged warnings. Kernel replay matched all 1,352 expected modules. The separate [listed ATS regression](checks/ListedATS.lean) compiled and passed replay. All 5,519 distinct axiom queries ran, including 54 new public results. The dependency traversal visited 44,538 declarations from 38,466 roots and found only propext, Classical.choice and Quot.sound.

## Binary ATS input

18 December 2026 · [Blocks 1195–1202](https://github.com/david-arruga/atl-lean-formalization/tree/95d383d7c5030c79ea4391b1f4bc8de3e0c23c88) · [Wire format, counts and examples](docs/listed-ats.md)

| Block | Checked result |
|---|---|
| 1195 | Compose bounded field readers and pack indexed directories. |
| 1196 | Recover the source with any suffix and reject strict truncations and extensions in whole-word mode. |
| 1197 | Separate syntax failure, invalid intersections and successful compilation. |
| 1198 | Count input bits exactly, including all repeated memberships. |
| 1199 | Cache menu widths and prove agreement with the reference row compiler. |
| 1200 | Erase counters and bound measured events on every word, including failed rows. |
| 1201 | Derive exponential bounds in input bits, balance input and output lengths and specify both Boolean answers. |
| 1202 | Exhibit exponential profile expansion and prove alternating bisimilarity to a one-state game. |

REP-004 remains partial. The [exclusions](docs/listed-ats.md#what-the-counts-exclude) prevent a machine-time claim. The scope and inventory are unchanged.

Lean 4.33.1 completed 1,347 build jobs with 13 unchanged warnings. Kernel replay matched all 1,345 expected modules. The separate [listed ATS regression](checks/ListedATS.lean) compiled and passed replay. All 5,465 distinct axiom queries ran, including 81 new public results. The dependency traversal visited 44,202 declarations from 38,135 roots and found only propext, Classical.choice and Quot.sound.

## Listed ATS compilation

18 December 2026 · [Blocks 1190–1194](https://github.com/david-arruga/atl-lean-formalization/tree/34b14b7db05849529e0baced196ad1161516ebd1) · [Input contract and costs](docs/listed-ats.md)

| Block | Checked result |
|---|---|
| 1190 | Select a listed proposal, scan candidate states and accept exactly a singleton intersection. |
| 1191 | Validate every joint profile of a row and emit labels, menus and destinations in canonical order. |
| 1192 | Bound scans for arbitrary typed rows and tighten the estimate for valid rows. |
| 1193 | Compile the pointed input, reject precisely failed intersections and recover the same model for every resolver satisfying the specification. |
| 1194 | Bound generated profile cells, list inspections, explicit table size and final word length across the input. |

REP-004 remains partial. Neither direction has a complete encoded machine-time proof. The counts in the inventory are unchanged.

Lean 4.33.1 completed 1,337 build jobs with 13 unchanged warnings. Kernel replay matched all 1,335 expected modules. The separate [listed ATS regression](checks/ListedATS.lean) compiled and passed replay. All 5,384 distinct axiom queries ran, including 54 new public results. The dependency traversal visited 43,707 declarations from 37,649 roots and found only propext, Classical.choice and Quot.sound.

## Independent choices and branching

18 December 2026 · [Blocks 1186–1189](https://github.com/david-arruga/atl-lean-formalization/tree/acab8f1d763a2ca83662c3d37852c3ac076b5f74) · [Proof and encoding](docs/satisfiability-upper-bounds.md#why-varying-the-signature-matters)

| Block | Checked claim |
|---|---|
| 1186 | Every vector of k independent bits occurs at an immediate successor. Any list covering those successors has length at least 2^k. |
| 1187 | A table with exactly 2^k states satisfies the formula everywhere and reaches every state in one step. |
| 1188 | All k players are mentioned. The encoding has 2k² mask bits. Fixed, supplied, tight and general SAT accept the canonical word for each positive k, with the fixed parameter set to k. |
| 1189 | A sparse table attaining the state minimum also attains the transition minimum of 2^(k+1)−1 entries. |

Lean 4.33.1 completed 1,332 build jobs with 13 unchanged warnings. Kernel replay matched all 1,330 expected modules. The separate [branching regression](checks/Branching.lean) compiled and passed replay. All 5,330 distinct axiom queries ran, including 29 new public results. The dependency traversal visited 43,434 declarations from 37,380 roots and found only propext, Classical.choice and Quot.sound.

## Recurrence and persistence

18 December 2026 · [Blocks 1180–1185](https://github.com/david-arruga/atl-lean-formalization/tree/5395e210f50d77e76df67b969118bde6a9786b7d) · [Finite family and scope](docs/recurrence.md)

| Block | Checked claim |
|---|---|
| 1180 | Quiet states admit exact one-step descriptions of the CTL temporal operators. |
| 1181 | Each one-player ATL formula agrees at all sufficiently high states with the same label. |
| 1182 | Only the top level permits infinitely many pulses. The resulting CTL pair separates existential recurrence and its dual. |
| 1183 | The indexed tables preserve paths in both directions. The translation to CTL accounts for both label conventions. |
| 1184 | Grand-coalition recurrence and empty-coalition persistence have no original ATL definitions, already with one player and one atom. |
| 1185 | The opposite polarities are definable by nested modalities on arbitrary concurrent games. |

Lean 4.33.1 completed 1,328 build jobs with 13 unchanged warnings. Kernel replay matched all 1,326 expected modules. The separate [table regression](checks/Recurrence.lean) compiled and passed replay. All 5,301 distinct axiom queries ran, including 45 new public results. The dependency traversal visited 43,350 declarations from 37,300 roots and found only propext, Classical.choice and Quot.sound.

## Alternation-free AMC

18 December 2026 · [Blocks 1176–1179](https://github.com/david-arruga/atl-lean-formalization/tree/09f39c2305a0ebd365947fb2f05a2eae1fa012a1) · [Argument and scope](docs/amc.md)

| Block | Checked claim |
|---|---|
| 1176 | Positive-normal-form syntax, binding, the dependency test and duality of the fragment |
| 1177 | Monotonicity, fixed-point equations, valuation independence for sentences and semantic duality |
| 1178 · EXP-005 | Every original ATL formula translates to a closed alternation-free sentence with the same truth set |
| 1179 · EXP-006 | A fixed strategic release property separates the languages on finite two-player games with two atoms |

Lean 4.33.1 completed 1,322 build jobs with 13 unchanged warnings. Kernel replay matched all 1,320 expected modules. The separate [binding regression](checks/AMC.lean) compiled and passed replay. All 5,256 distinct axiom queries ran, including 23 new public results. The dependency traversal visited 43,128 declarations from 37,144 roots and found only propext, Classical.choice and Quot.sound.

## Effectivity and ATL validity

18 December 2026 · [Blocks 1171–1175](https://github.com/david-arruga/atl-lean-formalization/tree/55d8c550ea5c19a174d8ae866245834dfb60c5df) · [Argument and scope](docs/effectivity.md)

| Block | Result |
|---|---|
| 1171 · REP-001 | CPre is playable. The range of actual joint outcomes generates the empty-coalition filter. |
| 1172 · REP-007 | The one-player cofinite example is playable and has no representing game. |
| 1173 · REP-008 | Localization validates guarded safety and strong until without a successor relation. |
| 1174 · REP-003 | Abstract soundness and finite completeness identify the validities for positive finite player signatures with a base atom. |
| 1175 · REP-002 | A unanimous-proposal game realizes exactly the truly playable functions for positive finite indexed players. Finite outcomes suffice for playability to imply true playability. |

Lean 4.33.1 completed 1,318 build jobs with 13 unchanged warnings. Kernel replay matched all 1,316 expected modules. The separate [boundary regression](checks/Effectivity.lean) compiled and passed replay. All 5,233 distinct axiom queries ran, including 39 new public results. The dependency traversal visited 42,894 declarations from 36,910 roots and found only propext, Classical.choice and Quot.sound.

## Coalition matching and its limits

18 December 2026 · [Blocks 1166–1170](https://github.com/david-arruga/atl-lean-formalization/tree/3720b9e3a62cfcb9988b01fedcaf282430a721da) · [Definitions and evidence](docs/model-representations.md#which-coalitions-must-be-matched)

- **1166 · EQ-007.** Two five-state systems match each row in both directions. The positive next formula for the complementary player separates their roots. All formulas using the row coalition alone agree. The test establishes a limit of the fixed-coalition clauses.
- **1167 · EQ-006.** Transfer follows the polarity of each occurrence. On image-finite games, Boolean next equivalence and full classical ATL equivalence for a chosen family both characterize bisimilarity for that family. The unrestricted family gives the existing relation.
- **1168 · EQ-006.** Positive theory inclusion characterizes one-way simulation under image finiteness. Both characterizations specialize to indexed ATSs via actual complementary responses. The comparison remains partial. No complexity classification for testing the relations is asserted.
- **1169 · REP-004.** The arrival construction covers both carriers and preserves every classical ATL formula. A [two-state test](checks/Arrival.lean) isolates a state with no incoming transition.
- **1170 · REP-004.** An enumeration of length q + m covers the target carrier. The membership list has at most k(m + m²) entries. Neither serialization time nor the reverse translation cost follows from this estimate.

Lean 4.33.1 completed 1,313 build jobs with 13 pre-existing warnings. Kernel replay matched all 1,311 library and example modules, including the import root. The [matrix](checks/CoalitionMatrices.lean) and [arrival](checks/Arrival.lean) regressions also passed separate kernel replay. The 5,194 distinct axiom queries matched the driver exactly. The dependency traversal visited 42,773 declarations from 36,789 roots and found only propext, Classical.choice and Quot.sound.

## Tight satisfiability and core inventory

18 December 2026 · [Blocks 1146–1165](https://github.com/david-arruga/atl-lean-formalization/commit/b086c7b4aca6b111fc4f0aa7bafccb4b0e908e69) · [Theorem and proof](docs/machine-choice.md#tight-satisfiability) · [Coverage review](ROADMAP.md#core-checkpoint)

**Tight ATL satisfiability on finite CGSs is EXPTIME-complete.** [TightComplete.complete](ATL/Complexity/TightComplete.lean) proves SAT-017 for the binary language requiring exactly the named players. A positive carrier is required, so empty support rejects. The 70 core entries now comprise 65 proved claims and five definitions.

| Blocks | Checked result |
|---|---|
| 1146–1150 | Common mask projection, arity, global occurrence test and exact indexed input layout |
| 1151–1156 | Rightward column scan, common return decision and bounded iteration over all players |
| 1157–1161 | Output identity, deletion, packing, full path and physical tape restoration |
| 1162–1165 | Validation, time bounds, decision and EXPTIME-completeness |

Lean 4.33.1 completed 1,306 build jobs with 13 pre-existing warnings. Kernel replay covered 1,304 modules and the separate [regression](checks/TightComplete.lean). The dependency traversal visited 42,597 declarations from 36,616 roots and found only propext, Classical.choice and Quot.sound. All 5,149 audit queries ran, including 67 new theorems. Interpreted and native executions agreed on 340 mask pairs, 511 short words, twelve structured inputs and the empty versus singleton support checks. These runs exercise compression, preparation and small decision predicates. The full exponential decision bound is verified by proof.

The inventory review expanded every ID range in the dependency map and matched it against the catalogue. All 118 entries appear exactly once. Every core entry has a Lean source link. The catalogue still has seven partial and 25 open entries, all outside the current core. This inventory check does not establish completeness of the literature survey.

## General satisfiability

18 December 2026 · [Blocks 1130–1145](https://github.com/david-arruga/atl-lean-formalization/commit/10dbbcc01ad29ecec9ae8472e20da40ca7d01295) · [Theorem and proof](docs/machine-choice.md#general-satisfiability)

**General ATL satisfiability on finite CGSs is EXPTIME-complete.** [GeneralComplete.complete](ATL/Complexity/GeneralComplete.lean) proves SAT-018 for binary inputs that permit additional players. A single tape machine handles every source width, including zero. SAT-017 still needs the upper bound for exactly the players named by the formula.

| Blocks | Checked result |
|---|---|
| 1130–1131 | Mask extension, forest reflection and insertion with cursor recovery |
| 1132–1135 | Three-bit dispatch, atom range checks and mask reads at the enlarged width |
| 1136–1138 | Instruction stream uniqueness, progress and bounded traversal |
| 1139–1142 | Malformed input rejection, tape restoration, header growth and output length |
| 1143–1145 | Quartic conversion budget, single-tape decision and EXPTIME-completeness |

Lean 4.33.1 completed 1,286 build jobs with 13 pre-existing warnings. Kernel replay covered 1,284 modules and the separate [regression](checks/GeneralComplete.lean). The dependency traversal visited 42,321 declarations from 36,360 roots and found only propext, Classical.choice and Quot.sound. All 5,082 audit queries ran, including 42 new theorems. Interpreted and native executions agreed on the conversion machine for 2,047 binary words of length at most ten and 92 structured cases. They also checked the zero-width language distinction. The exponential decision machine is verified by proof.

## Finite validity and signature hardness

18 December 2026 · [Blocks 1115–1129](https://github.com/david-arruga/atl-lean-formalization/commit/40b58e351f969fffd530c939eefe78af92a5d22c) · [Validity](docs/machine-choice.md#finite-validity) · [Signature reductions](docs/machine-choice.md#tight-and-general-hardness)

**Finite ATL validity is EXPTIME-complete for each fixed positive player count.** [ValidComplete.complete](ATL/Complexity/ValidComplete.lean) proves SAT-024 for finite CGSs on binary words. [TightHard.both](ATL/Complexity/TightHard.lean) proves EXPTIME-hardness for both tight and general satisfiability. SAT-017 and SAT-018 still require upper bounds.

| Blocks | Checked result |
|---|---|
| 1115–1117 | Header scans and insertion of the negation code in exactly 6B + 15 ticks on B bits with two headers |
| 1118–1121 | Syntax preservation, guarded unsatisfiability, clock and total decision |
| 1122–1124 | Complemented source, exact negated output, logarithmic space and EXPTIME-completeness |
| 1125 | General hardness from empty support |
| 1126–1129 | Single-player support clause, target decomposition, logarithmic-space writer and tight hardness |

Lean 4.33.1 completed 1,270 build jobs with 13 pre-existing warnings. Kernel replay covered 1,268 modules and the separate [regression](checks/ValidComplete.lean). The dependency traversal visited 42,168 declarations from 36,211 roots and found only propext, Classical.choice and Quot.sound. The 5,040 audit queries ran in two groups of 5,024 and 16, including 47 new theorems. Interpreted and native executions agreed on all 2,047 input words of length at most ten for the tag machine, 12 validity output comparisons, four tight output comparisons and small language checks. Proofs establish the full machine bounds. The executable checks exercise the insertion machine, decision predicates and output decompositions.

## Fixed SAT completeness

18 December 2026 · [Blocks 1099–1114](https://github.com/david-arruga/atl-lean-formalization/commit/3fed18c9227a9b57c593e34e842de0d0068fb980) · [Theorem scope and proof](docs/machine-choice.md#fixed-player-satisfiability)

**ATL satisfiability on finite CGSs is EXPTIME-complete for every fixed positive player count.** [FixedComplete.complete](ATL/Complexity/FixedComplete.lean) proves SAT-013 on binary words. The machine checks the player header and charges the rewind. The logarithmic-space reduction emits a full empty mask for every strategic operator. Atom counts may vary.

| Blocks | Checked result |
|---|---|
| 1099–1101 | Unary header check, rejection and bounded decision on arbitrary words |
| 1102–1103 | Empty support, semantic transfer and binary masks |
| 1104–1108 | Boolean composition, transition table, bit loops, clock and position rules |
| 1109–1112 | Headers, deadline, acceptance, global invariant and initial row |
| 1113–1114 | Exact first halt, logarithmic space, polynomial time and EXPTIME-completeness |

Lean 4.33.1 completed 1,255 build jobs with 13 pre-existing warnings. Kernel replay covered 1,253 modules and the separate [regression](checks/FixedComplete.lean). The dependency traversal visited 42,048 declarations from 36,091 roots and found only propext, Classical.choice and Quot.sound. All 4,993 audit queries ran, including 63 new theorems. Interpreted and native executions agreed on 3,577 header cases, 20 reduction words and small formula checks. The regression executes the header machine and checks the output decomposition and parser. The full tape reduction and decision bounds are verified by proof.

## Supplied SAT completeness

18 December 2026 · [Blocks 1078–1098](https://github.com/david-arruga/atl-lean-formalization/commit/3efb98463a849dc68e1eb0ebe90e5ac93aaded95) · [Theorem scope and proof](docs/machine-choice.md#complete-supplied-sat-reduction)

**Supplied-signature ATL satisfiability is EXPTIME-complete on finite CGSs.** [SuppliedComplete.complete](ATL/Complexity/SuppliedComplete.lean) combines the deterministic upper bound with a logarithmic-space reduction from every EXPTIME language. The reduction uses one player. [SerialHardness.hard](ATL/Complexity/SerialHardness.lean) proves finite serial CTL hardness with Booleans, AX and AG. Both classifications use polynomial-time many-one reductions. SAT-011 and the CGS formulation of SAT-014 are proved.

| Blocks | Checked result |
|---|---|
| 1078–1083 | Right shift, register preservation and complete address equality including leading zeros |
| 1084–1088 | Probe and rewind, input and default clauses, final blank and initial-row machine |
| 1089–1095 | Reversible index copies, nested counters, carry and borrow, clock and position updates |
| 1096 | Exact target at first halt with eight register slots and a uniform logarithmic work-space bound |
| 1097 | Finite serial AX/AG hardness for the shared binary format |
| 1098 | Supplied CGS completeness, executable-language equivalence, one-player hardness and composition with the decider |

Lean 4.33.1 completed 1,239 build jobs with 13 pre-existing warnings. Kernel replay covered 1,237 modules and the separate [regression](checks/SuppliedComplete.lean). The dependency traversal visited 41,702 declarations from 35,745 roots and found only propext, Classical.choice and Quot.sound. All 4,930 audit queries ran, including 82 new public theorems. The dependency traversal also checked both private shift lemmas. Interpreted and native executions agreed on 511 shift cases and 19 word comparisons. The full tape writer is verified by proof. The regression executes its shift control and checks the canonical word and stream, without simulating the entire reduction.

The earlier interpreted and native runs of the optional [guard simulation](checks/HardGuard.lean) finished after 408,058 transitions, using 50 cells and emitting the expected 1,519 bits. This measurement concerns the prefix only.

## Verified SAT prefix

18 December 2026 · [Blocks 1058–1077](https://github.com/david-arruga/atl-lean-formalization/commit/7bb2b4244e8792c2f2616d03bd771459b151e3d8) · [Proof boundary](docs/machine-choice.md#atom-and-guard-transducer)

**SAT-011 and SAT-014 remain partial.** [HardGuardMachine.timed](ATL/Complexity/HardGuardMachine.lean) gives a polynomial-time tape transducer for the exact prefix through the time-zero guard. [HardGuard.split](ATL/Complexity/HardGuard.lean) identifies the remaining word. It starts with the initial row. The complete writer still needs its own first-halt proof.

| Blocks | Checked result |
|---|---|
| 1058–1062 | Atom offsets, capacity, high marker, literal output and fixed atom fields |
| 1063–1064 | Exact first atom including the all-zero padded identifier |
| 1065–1067 | Live indices, reversible comparisons and traversal of d+z positions |
| 1068–1071 | Deadline loop, next-marker allocation and polynomial first halt through the deadline |
| 1072–1074 | Composition of fixed formulas, accepting cells, uniqueness and the separate local transition table |
| 1075–1077 | Variable-length Boolean folds, zero test and exact prefix before the initial row |

Lean 4.33.1 completed 1,218 build jobs with 13 pre-existing warnings. Kernel replay covered 1,216 modules and the [regression](checks/HardGuard.lean). The dependency traversal visited 40,987 declarations from 35,031 roots and found only propext, Classical.choice and Quot.sound. All 4,848 audit queries ran, including 83 new theorems. Interpreted and native executions agreed on 18 word comparisons and two tape simulations. The optional `--extended` simulation through the guard was still pending at the checkpoint and is excluded from these counts.

A development version of the range proof produced a warning and a dependency on Lean's placeholder axiom when using local notation in section variable types. The checked version expands those types explicitly. The direct dependency traversal and the individual queries both exclude placeholder axioms.

## Streaming SAT translation

18 December 2026 · [Blocks 1046–1057](https://github.com/david-arruga/atl-lean-formalization/commit/f81db1ae6e044f5731ec2e4bbe8d198e37c03c62) · [Stream and machine](docs/machine-choice.md#streaming-the-reduction)

**SAT-011 and SAT-014 remain partial.** [HardStream.exactStream](ATL/Complexity/HardStream.lean) emits the entire polynomial-length one-player ATL translation in canonical order without building the formula tree. [HardHeaderMachine](ATL/Complexity/HardHeaderMachine.lean) proves logarithmic work space and polynomial time for both headers. The payload still needs a transducer with a proved first-halt bound.

| Blocks | Checked result |
|---|---|
| 1046–1047 | Prefix tags and masks, left-to-right loops for right-associated Boolean syntax |
| 1048–1049 | Deadline, bit tests, carry and borrow expressions, time and position updates |
| 1050–1051 | Fixed transition tables, accepting cells and a sequential initial row including the final blank |
| 1052–1053 | Equality for every consumer and initial state, collection and counting |
| 1054–1055 | Four source-preserving additions compute twice the clock width on tape |
| 1056–1057 | Canonical header prefix, scratch restoration and a polynomial first halt for the header machine |

Lean 4.33.1 completed 1,198 build jobs with 13 pre-existing warnings. Kernel replay covered 1,196 modules and the [stream regression](checks/HardStream.lean). The dependency traversal visited 40,389 declarations from 34,440 roots and found only propext, Classical.choice and Quot.sound. All 4,765 audit queries ran, including 55 new theorems. Interpreted and native executions agreed on 19 complete stream comparisons and six header simulations.

## Polynomial SAT output length

17 December 2026 · [Blocks 1039–1045](https://github.com/david-arruga/atl-lean-formalization/commit/e3651240b1fd2c02b573e174a43ffbdab5588569) · [Size and hypotheses](docs/machine-choice.md#binary-output-length)

**SAT-011 and SAT-014 remain partial.** [HardPolynomial.translation](ATL/Complexity/HardPolynomial.lean) maps every EXPTIME language to supplied-signature ATL satisfiability on binary words. It preserves membership and bounds output length by a polynomial. The target uses one player. [HardWriter.complete_of_writer](ATL/Complexity/HardWriter.lean) still requires a transducer that emits those bits and first halts in polynomial time.

| Blocks | Checked result |
|---|---|
| 1039–1040 | Expanded Boolean folds and bit comparisons, including both polarities of each update |
| 1041–1042 | Machine tables, initial row, three offsets and the full payload |
| 1043 | Exact parse, binary length and preservation of finite satisfiability |
| 1044 | Polynomial in the original input length, including constant exponents and empty inputs |
| 1045 | First-halt requirement, logarithmic-space sufficient condition and conditional completeness |

Lean 4.33.1 completed 1,186 build jobs with 13 pre-existing warnings. Kernel replay covered 1,184 modules and the [binary regression](checks/HardWord.lean). The dependency traversal visited 40,239 declarations from 34,290 roots and found only propext, Classical.choice and Quot.sound. All 4,710 audit queries ran, including 33 new theorems. Interpreted and native executions agreed on 18 examples. Each round trip preserved the word, and the parser rejected both a missing last bit and an extra trailing bit.

## Finite serial CTL translation

17 December 2026 · [Blocks 1024–1038](https://github.com/david-arruga/atl-lean-formalization/commit/f9fbcd6001af9cbe38166622095659b25e21130d) · [Construction](docs/machine-choice.md#exponential-time-to-finite-serial-satisfiability)

**SAT-011 partial.** [HardReduction.semantic](ATL/Complexity/HardReduction.lean) gives each EXPTIME language a fixed machine and exponent. For every input, the resulting formula has a finite serial model exactly when the machine accepts. [HardFragment.fragment](ATL/Complexity/HardFragment.lean) restricts the syntax to Booleans, AX and AG. The polynomial-time binary writer and the charged transfer to ATL remain open.

| Blocks | Checked result |
|---|---|
| 1024–1028 | Carry and borrow, circular offsets, Boolean expansion and guarded successor fields |
| 1029–1032 | Disjoint atom numbers, one common triple, initial row and global rule |
| 1033 | Induction on the decoded clock in an arbitrary satisfying graph |
| 1034–1036 | Finite tagged graph, earlier children and accepting root |
| 1037–1038 | Equivalence for every EXPTIME language and syntax certificate |

Lean 4.33.1 completed 1,179 build jobs with 13 pre-existing warnings. Kernel replay covered 1,177 modules and the separate [regression](checks/HardCTL.lean). The dependency traversal visited 40,117 declarations from 34,168 roots and found only propext, Classical.choice and Quot.sound. All 4,677 audit queries ran, including 57 new theorems. Interpreted and native checks agreed on all three offsets at 2,044 addresses across nine clock widths and six formula trees. The regression proves the immediate-halt equivalence for either answer and arbitrary input.

## Supplied SAT in EXPTIME

17 December 2026 · [Blocks 996–1023](https://github.com/david-arruga/atl-lean-formalization/commit/cfb238f0054c06b86aa52d0c65881a818fb89d98) · [Proof and cost model](docs/satisfiability-upper-bounds.md#full-binary-decision)

**SAT-009 proved.** [SATFullDecision.membership](ATL/Complexity/SATFullDecision.lean) places finite CGS satisfiability with a supplied positive player signature in EXPTIME. One deterministic machine handles every binary word, including malformed inputs, with a first halt by 2^(364(B+2)²) transitions for B input bits. There is no restriction on eventuality claims. SAT-011 hardness and the other signature transfers remain separate.

| Blocks | Checked result |
|---|---|
| 996–1000 | Freeze the original live bank, seek the temporal source and append a new bit for each subset in order |
| 1001–1003 | Commit a synchronous layer, prove stability and stop on the first unchanged round |
| 1004–1012 | Read the parent's witness, erase the table, restore the source and bound one complete query |
| 1013–1018 | Share the alphabet with the next test, cover all claims by a reverse source sweep and decide the full row predicate |
| 1019–1023 | Prune through equality, validate binary input, test the root and prove deterministic EXPTIME membership |

Lean 4.33.1 completed 1,164 build jobs with 13 pre-existing warnings. Kernel replay covered 1,162 modules and the separate binary SAT regression. All 4,620 distinct audit queries ran, including 78 new public theorems. The independent dependency walk visited 39,662 declarations from 33,809 roots and reported only propext, Classical.choice and Quot.sound.

The [regression](checks/SATFull.lean) runs the actual binary machine. It checks four invalid or zero-player inputs, an atom, a contradiction, strong until and negated always. For valid inputs it compares the answer to the semantic decision and checks the final head and all 256 fixture cells. The [earlier witness tests](checks/SATWitness.lean) distinguish a pending cycle from a goal reachable in two layers. These experiments supplement the proof over all words.

| Valid input | Answer | Machine transitions |
|---|---|---:|
| Atom | True | 8,394 |
| Negated excluded middle | False | 476,313 |
| Strong until with identical operands | True | 2,163,026 |
| Negated always with an empty coalition | True | 3,316,600 |

## Supplied SAT witness cell

17 December 2026 · [Blocks 979–995](https://github.com/david-arruga/atl-lean-formalization/commit/6cf79c6a979af9dac93c4c429a5b1474b5ee83f4) · [Transition bounds](docs/satisfiability-upper-bounds.md#physical-witness-cell)

[SATDirectionLayer.call](ATL/Complexity/SATDirectionLayer.lean) computes one witness cell for either until or negated always within 2^(20B+55) transitions. It starts at the temporal occurrence with the previous layer already scattered, restores the tape and exits at −3. The layer sweep and its integration into elimination remain open. The binary decision bound still assumes no eventuality claims. SAT-011 hardness remains independent.

| Blocks | Checked result |
|---|---|
| 979–981 | Signed marker, passive tape views and branching with different control sizes |
| 982–985 | Restoring implication visitor, profile loop, workspace preparation and erasure |
| 986–989 | Compare the generated continuation to retained requests and find the unique copy even after deduplication |
| 990–993 | Install and clear the marker, read the claim and goal, and compute a typed row update |
| 994–995 | Transition bounds and agreement with the next witness layer at every height |

Lean 4.33.1 completed 1,136 build jobs with 13 pre-existing warnings. Kernel replay covered 1,134 modules and the separate witness-cell regression. All 4,542 distinct audit queries ran, including 39 new public theorems. The independent dependency walk visited 39,090 declarations from 33,240 roots and reported only propext, Classical.choice and Quot.sound.

Run `lake env lean --run checks/SATDirection.lean`. The [regression](checks/SATDirection.lean) compares answers, final head positions and all 256 fixture cells. Native and interpreted transition counts agree.

| Fixture | Answer or destination | Transitions |
|---|---|---:|
| Generated continuation with an earlier explicit X | Address 4 from address 8 | 3,141 |
| Until at height one | False | 28,662 |
| Until at height two | True | 51,767 |
| Negated always at height one | False | 23,784 |
| Negated always at height two | True | 51,115 |

## Supplied SAT witness layers

17 December 2026 · [Blocks 969–978](https://github.com/david-arruga/atl-lean-formalization/commit/9ad7cb964cf7ded9756111a783d78aa4ff637f12) · [Transition bounds](docs/satisfiability-upper-bounds.md#witness-layers)

[SATWitnessLayers.correct](ATL/Complexity/SATWitnessLayers.lean) connects two Boolean buffers to finite witnesses for until and negated always. [SATWitnessScan.call](ATL/Complexity/SATWitnessScan.lean) checks a child on a prepared previous-layer bank. A complete restoring controller for witness layers and SAT-011 hardness remain open. The binary time theorem still assumes no eventuality claims.

| Blocks | Checked result |
|---|---|
| 969–970 | Signed trigger decoding, exact coverage and empty direction sets when there are no slots |
| 971–972 | Previous-layer child selection and simultaneous updates at every height |
| 973–974 | Fixed subset addresses and a physical scan that can start outside the previous layer |
| 975–976 | Restoring trigger at the continuation address and nonempty directions for typed pending rows |
| 977–978 | Goal-free rejection, agreement with elimination and an aggregate budget for two subroutines |

Lean 4.33.1 completed 1,119 build jobs with 13 pre-existing warnings. Kernel replay covered 1,117 modules and the separate witness regression. All 4,503 distinct audit queries ran, including 30 new public theorems. The independent dependency walk visited 38,822 declarations from 32,972 roots and reported only propext, Classical.choice and Quot.sound.

Run `lake env lean --run checks/SATWitness.lean`. Interpreted and native executions agree on 272 row updates across both eventualities and all four two-player coalitions. A self-loop passes the next test but never establishes the goal. Adding a goal row lets the pending parent pass at height two. The [regression](checks/SATWitness.lean) also checks reordered and duplicate rows, elimination decisions and empty direction sets.

## Supplied SAT general next

17 December 2026 · [Blocks 951–968](https://github.com/david-arruga/atl-lean-formalization/commit/86d17496f9f3c747f0ff2ba31302e1de3b9ab743) · [Transition bounds](docs/satisfiability-upper-bounds.md#general-next-test)

[SATAdapterNext.call](ATL/Complexity/SATAdapterNext.lean) checks every required successor on a live row, including zero retained requests and arbitrary coalitions. [SATAdapterDecision.exponential](ATL/Complexity/SATAdapterDecision.lean) decides supplied inputs whose closure contains no eventuality claim within 2^(350(B+2)²) transitions for B input bits. Eventuality witnesses and SAT-011 hardness remain open.

| Blocks | Checked result |
|---|---|
| 951–954 | Align the owner mask at cell three, initialize the unary tracks and preserve both rows |
| 955–958 | Count preceding requests, derive the total and width, copy the owner and erase the guard workspace on either answer |
| 959–962 | Embed both tape layouts in the matrix alphabet and connect the guard ports to matching |
| 963–966 | Scan live children, return to the profile, advance or stop early and restore the row delimiter |
| 967–968 | Bound every transition and compose with binary parsing, elimination and root acceptance under the closure hypothesis |

Lean 4.33.1 completed 1,109 build jobs with 13 pre-existing warnings. Kernel replay covered 1,107 modules and the separate adapter regression. All 4,473 distinct audit queries ran, including 53 new public theorems. The independent dependency walk visited 38,659 declarations from 32,810 roots and reported only propext, Classical.choice and Quot.sound.

The [adapter regression](checks/SATAdapter.lean) agreed in interpreted and native modes on all answers and transition counts. It rejects three malformed words and accepts an atom in 8,842 transitions. The 56 signed tests include generated and explicit requests, empty and grand coalitions. The one-slot scans take 57,681 and 51,854 transitions for success and failure respectively. The two-slot scan with different owners rejects in 154,567 transitions. These row tests check the final head and all 256 fixture cells.

## Supplied SAT physical vote guards

17 December 2026 · [Blocks 927–950](https://github.com/david-arruga/atl-lean-formalization/commit/eb1a243c22c455f56521a316b670eb45284a01ef) · [Transition bounds](docs/satisfiability-upper-bounds.md#derived-sizes-and-physical-vote-guards)

[SATSizeNext.nextTest](ATL/Complexity/SATSizeNext.lean) derives both unary sizes and restores a clean live row given a profile visitor. [SATGuardContract.semantic](ATL/Complexity/SATGuardContract.lean) verifies both signed guards for any active request on prepared tracks. The guard board still needs to be constructed inside the live-child scan. Eventuality witnesses and SAT-011 hardness remain separate.

| Blocks | Checked result |
|---|---|
| 927–932 | Probe header and retained ranks, write unary arguments, restore both tracks and the head |
| 933–934 | Conditional next test on a clean row with size extraction and cleanup charged |
| 935–940 | Construct a player address, extend it by a count or rank, test the unary boundary and erase scratch |
| 941–943 | Detect rank zero, handle the spare digit and bound local queries |
| 944–948 | Move the player index, inspect membership, stop at the designated outsider and prove the scan rules |
| 949–950 | Positive and negative guard machines, semantic agreement and transition bounds |

Lean 4.33.1 completed 1,091 build jobs with 13 pre-existing warnings. Kernel replay covered 1,089 modules and the separate guard regression. All 4,420 distinct audit queries ran, including 88 new public theorems. The independent dependency walk visited 38,291 declarations from 32,442 roots and reported only propext, Classical.choice and Quot.sound.

The [guard regression](checks/SATGuard.lean) agreed in interpreted and native modes, including exact transition counts. Four size fixtures cover zero slots, a collision, mixed explicit and generated requests, and a three-player header. They use constant visitors to exercise both exits. Of 572 separate signed guard calls, 400 cover every mask, digit pair, target and sign for two agents and two slots. Another 12 cover one player and one slot, and 160 cover five selected profiles with three players. Each call checks its final head and all 256 fixture cells.

## Supplied SAT profile enumeration

17 December 2026 · [Blocks 907–926](https://github.com/david-arruga/atl-lean-formalization/commit/c3bcc563ac44bf9093289c54005979b225067440) · [Transition bounds](docs/satisfiability-upper-bounds.md#physical-profile-enumeration)

[SATProfileDirect.all_signed](ATL/Complexity/SATProfileDirect.lean) equates universal legal successor search with universal signed matching for arbitrary coalitions and a positive slot count. [SATProfileSearch.call](ATL/Complexity/SATProfileSearch.lean) includes zero slots and implements profile enumeration given two unary sizes and a restoring child test. Producing those sizes from the input, implementing physical guards, integrating the visitor and checking eventualities remain open.

| Blocks | Checked result |
|---|---|
| 907–910 | Unary fields, arithmetic increment, carry, overflow and agreement with profile indices |
| 911–913 | Reset, field addresses and reversible digit readout |
| 914–918 | Append, repeat, build fields from two unary arguments and erase the workspace |
| 919–922 | Context track, early termination, conditional next test and transition bounds |
| 923–926 | Legal coverage, direct signed profiles, guard correctness and universal search equivalence |

Lean 4.33.1 completed 1,067 build jobs with 13 pre-existing warnings. Kernel replay covered 1,065 modules and the separate profile regression. All 4,332 distinct audit queries ran, including 65 new public theorems. The independent dependency walk visited 37,797 declarations from 31,952 roots and reported only propext, Classical.choice and Quot.sound.

The [regression](checks/SATProfile.lean) agreed in interpreted and native modes. Seven layouts covered 205 counter states, including zero players, radix one, full overflow and carry across several fields. Physical checks compare the head and 256 cells. Across four formulas, 6,152 comparisons of direct and original universal search agreed for every local parent and subset of candidate types. Cases cover no requests, disjoint coalitions, empty and grand coalitions, and repeated use of the same coalition. The comparison uses the functional child predicate.

## Supplied SAT uniform common coalition

17 December 2026 · [Blocks 887–906](https://github.com/david-arruga/atl-lean-formalization/commit/8072d1c326f672cd3b513ad1c4f5c58558dcb40d) · [Transition bounds](docs/satisfiability-upper-bounds.md#uniform-common-coalition-decision)

[SATUniformCommon.exponential](ATL/Complexity/SATUniformCommon.lean) removes the slot ceiling. The same binary machine works for every positive number of retained next requests sharing one nonempty proper coalition, provided the closure has no eventuality claims. It also rejects malformed words. General coalitions and eventuality witnesses remain open.

| Blocks | Checked result |
|---|---|
| 887–888 | Independent register workspaces and sign-selective rank queries |
| 889–891 | Matching over both descriptor passes with the saved pair |
| 892–896 | Live-child traversal, rollback and agreement with the ordered-pair test |
| 897–899 | Delimiter probes, nested quantifiers and a uniform next test |
| 900–904 | Tape permutations, pruning, binary input and acceptance |
| 905–906 | Row clock and first halt under the fragment hypothesis |

Lean 4.33.1 completed 1,047 build jobs with 13 pre-existing warnings. Kernel replay covered 1,045 modules and the separate matrix regression. All 4,267 distinct audit queries ran, including 59 new public theorems. The independent dependency walk visited 37,413 declarations from 31,596 roots and reported only propext, Classical.choice and Quot.sound.

The [matrix regression](checks/SATMatrix.lean) agreed in interpreted and native modes, including exact transition counts. On an asymmetric singleton the ordered pairs (0,1) and (1,0) returned false and true respectively. The same next machine produced both answers for one and two slots. Three malformed inputs were rejected. A full binary run for one slot accepted in 234,839 transitions and matched the output tape. Restoring calls check the head and all 256 fixture cells.

## Supplied SAT coalition agreement

17 December 2026 · [Blocks 878–886](https://github.com/david-arruga/atl-lean-formalization/commit/ecfc98ccd394a0e12ffaab09349ea6397f00b536) · [Transition bounds](docs/satisfiability-upper-bounds.md#coalition-agreement-and-bounded-dispatch)

[SATCommonCheck.spec](ATL/Complexity/SATCommonCheck.lean) characterizes a positive number of retained slots sharing one nonempty proper coalition. [SATBoundedDecision.exponential](ATL/Complexity/SATBoundedDecision.lean) covers all such inputs up to a fixed slot ceiling without eventuality claims. The structural test works for arbitrary counts. The decision machine still depends on the ceiling.

| Blocks | Checked result |
|---|---|
| 878–879 | Locate the final retained request and read a player bit there while preserving the original address |
| 880–882 | Pairwise equality, recognition of the full common-coalition hypothesis and a polynomial clock |
| 883–884 | Exact positive count test and selection of the matching pair matrix |
| 885–886 | Single-exponential bound and binary decision under the fragment hypothesis |

Lean 4.33.1 completed 1,027 build jobs with 13 pre-existing warnings. Kernel replay covered 1,025 modules and the separate register regression. All 4,208 distinct audit queries ran, including 25 new public theorems. The independent dependency walk visited 37,098 declarations from 31,281 roots and reported only propext, Classical.choice and Quot.sound.

The [register regression](checks/SATRegister.lean) agreed in interpreted and native modes. Nine structural fixtures include masks 100 and 101 differing only at the last player, equal masks on distinct requests and a generated continuation. Eight row calls exercise both semantic answers with one or two slots and ceilings one and two. A complete binary run with one slot and ceiling two accepted in 244,823 transitions and matched the expected output tape.

## Supplied SAT variable registers

17 December 2026 · [Blocks 860–877](https://github.com/david-arruga/atl-lean-formalization/commit/39f3060107bbb6574631e69ae8c28a2137eb2ee1) · [Transition bounds](docs/satisfiability-upper-bounds.md#variable-registers)

[SATRegisterEqual.index](ATL/Complexity/SATRegisterEqual.lean) checks a slot number supplied on tape. [SATRegisterTeams.call](ATL/Complexity/SATRegisterTeams.lean) verifies that every retained next request has a nonempty proper coalition. Neither loop needs the slot count in finite control. Two distinct coalitions can pass this test. The common-coalition decision still assumes a fixed positive slot count and excludes eventuality claims.

| Blocks | Checked result |
|---|---|
| 860–863 | Unary target, counter, return addresses and restoring equality |
| 864–866 | Write and release a rank, locate a slot and link its address to the request |
| 867–869 | Traverse retained slots with early exit and cleanup |
| 870–872 | Read the coalition bit for a supplied player |
| 873–875 | Detect the end of the player field and quantify over its bits |
| 876–877 | Check all coalitions for nonempty proper membership and bound transition counts |

Lean 4.33.1 completed 1,018 build jobs with 13 pre-existing warnings. Kernel replay covered 1,016 modules and the separate register regression. All 4,183 distinct audit queries ran, including 60 new public theorems. The independent dependency walk visited 36,922 declarations from 31,105 roots and reported only propext, Classical.choice and Quot.sound.

The [six regression cases](checks/SATRegister.lean) agreed in interpreted and native modes, including transition counts. Each call checks its answer, final head and all 256 fixture cells. Cases include zero slots, two different proper coalitions, a collision between explicit and generated requests, a grand coalition after a proper one, an empty coalition and three slots with three players.

## Supplied SAT slot indices

17 December 2026 · [Blocks 847–859](https://github.com/david-arruga/atl-lean-formalization/commit/70a9ba3e0d5e62c8901662592e3f194797d10303) · [Transition bounds](docs/satisfiability-upper-bounds.md#slot-indices-and-a-common-coalition)

[SATRankIndex.index](ATL/Complexity/SATRankIndex.lean) identifies the slot number from earlier retained words. [SATRankGuard.index](ATL/Complexity/SATRankGuard.lean) checks a fixed index and restores both rows. [SATCommonDecision.exponential](ATL/Complexity/SATCommonDecision.lean) gives one machine per fixed positive slot count for a shared nonempty proper coalition without eventuality claims. Uniform guards, profile control and witnesses remain open.

| Blocks | Checked result |
|---|---|
| 847–849 | Retained word order, prefix rank and reverse mark invariant |
| 850–853 | Previous slot, finite threshold test, source restoration and rank clock |
| 854–855 | Realizability and sufficiency of all ordered pairs for a shared nonempty proper coalition |
| 856–857 | Physical vote guards and a fixed-size matrix of live child scans |
| 858–859 | Transition bounds and conditional binary decision for the fragment |

Lean 4.33.1 completed 1,000 incremental build jobs with 13 pre-existing warnings. Kernel replay covered 998 modules and the separate rank regression. All 4,123 distinct audit queries ran, including 47 new public theorems. The independent dependency walk visited 36,531 declarations from 30,715 roots and reported only propext, Classical.choice and Quot.sound.

The [regression](checks/SATRank.lean) agreed in interpreted and native modes. It checks 32 index comparisons including a repeated request and an explicit X coinciding with a G continuation. For two nested X operators with the same one-player coalition in a two-player signature, all 8 parent types and 256 subsets of child types gave 2,048 agreements between the four-pair test and all 25 digit profiles. The physical two-slot next test accepted and rejected singleton cases in 61,468 and 109,546 transitions respectively, restoring the head and 256 cells. These runs exercise the next test. Binary composition is covered by the theorem. Three negative controls exhibit failures of unrestricted pair reduction.

## Supplied SAT signed matching

17 December 2026 · [Blocks 835–846](https://github.com/david-arruga/atl-lean-formalization/commit/3420e1bca18083461bc812e41f6d6c48823a67db) · [Transition bounds](docs/satisfiability-upper-bounds.md#signed-matching-sweeps)

[SATSlotMatch.call](ATL/Complexity/SATSlotMatch.lean) implements Matches on typed rows given restoring vote guards. [SATSingleNext.call](ATL/Complexity/SATSingleNext.lean) supplies a concrete next test for one slot. [SATSingleDecision.exponential](ATL/Complexity/SATSingleDecision.lean) covers parse failures and one-slot inputs without eventuality claims. General profile generation, vote guards and witness tests remain open.

| Blocks | Checked result |
|---|---|
| 835–837 | Retained addresses, coalition and operand positions, slot coverage and typed agreement with Matches |
| 838–841 | Paired Boolean tests, local lookups, conditional guard calls and restoring traversal |
| 842–843 | Match visitor clock and composition with the live child scan |
| 844–846 | Strongest single-slot profile, concrete next test and restricted binary decision |

Lean 4.33.1 completed 987 incremental build jobs with 13 pre-existing warnings. Kernel replay covered 985 modules and the separate matching regression. All 4,076 distinct audit queries ran, including 38 new public theorems. The independent dependency walk visited 36,288 declarations from 30,482 roots and reported only propext, Classical.choice and Quot.sound.

The [regression](checks/SATSingle.lean) produced identical native and interpreted output. The binary machine accepted an X formula in 197,304 transitions. Six calls exercised both outcomes for a negated operand and the generated G and U continuations. A mixed G and X example used two slots and all five one-player profiles. Its ten calls supplied guard bits from the reference profile, then compared the physical visitor with Matches. The fragment checks also prove that repeating the same X request still qualifies and that a G example falls outside the decision theorem. The reference Boolean test rejects the negation of a strategic next tautology. Each visitor call checked the return to −3 and restoration across 256 cells.

## Supplied SAT paired controller

17 December 2026 · [Blocks 828–834](https://github.com/david-arruga/atl-lean-formalization/commit/4a52e184380fd0a697f3a1981e0b1db584b0da7d) · [Transition bounds](docs/satisfiability-upper-bounds.md#paired-pruning-controller)

[SATPairDecision.compose](ATL/Complexity/SATPairDecision.lean) connects binary input, paired pruning and final acceptance with the original conditional clock. [SATPairFragment.decision](ATL/Complexity/SATPairFragment.lean) gives a concrete machine on words that fail parsing or have no next slots. [SATPairChecks.sufficient](ATL/Complexity/SATPairChecks.lean) still requires bounded one-step and witness tests for unrestricted supplied SAT.

| Blocks | Checked result |
|---|---|
| 828–830 | Involutive symbol exchange, simultaneous outer commit and iteration through the stationary round |
| 831–832 | Binary parsing, paired type vector, acceptance and a word-specific decision theorem |
| 833 | Composition of successor and witness tests on reachable vectors |
| 834 | Concrete nested pruning without next slots and rejection on parse failure |

Lean 4.33.1 completed 975 incremental build jobs with 13 pre-existing warnings. Kernel replay covered 973 modules and the separate paired regression. All 4,038 distinct audit queries ran, including 26 new public theorems. The independent dependency walk visited 36,107 declarations from 30,309 roots and reported only propext, Classical.choice and Quot.sound.

The [regression](checks/SATPair.lean) ran in interpreted and native modes with identical output. All 16 four-bit live vectors were tested for both a round and a full loop. The comparison requires a later parent to see an earlier child whose deletion is pending. Four malformed inputs were rejected. Starting from binary words, the machine accepted an atom and its negation separately and rejected the negation of their disjunction. The respective transition counts were 7,714, 23,184 and 475,589. The harness checks the head and 256 tape cells for each successful parse against the reference survivors after the final root probe.

## Supplied SAT live child scans

17 December 2026 · [Blocks 819–827](https://github.com/david-arruga/atl-lean-formalization/commit/bb9f2d01636880b15f1eefa2ceb7d684b4852479) · [Transition bounds](docs/satisfiability-upper-bounds.md#restoring-live-child-scans)

[SATChildAny.call](ATL/Complexity/SATChildAny.lean) scans the old live vector and restores the parent, scratch track and head. [SATChildSearch.profile](ATL/Complexity/SATChildSearch.lean) recovers the one-profile decision given a restoring matching visitor. [SATChildClock.all_scans](ATL/Complexity/SATChildClock.lean) bounds the scan transitions. Profile control, matching, extended alphabet integration and eventuality witnesses remain open.

| Blocks | Checked result |
|---|---|
| 819–820 | Blank scratch exposes the old snapshot. Rollback restores it and reports changes. |
| 821–823 | A synchronized scan skips dead children and returns the existential answer. |
| 824 | The answer agrees with selectChild for a visitor implementing the encoded test. |
| 825–826 | Paired membership queries, a concrete comparison of root bits and the empty-slot shortcut |
| 827 | One-profile and aggregate bounds for scan transitions |

Lean 4.33.1 completed 968 incremental build jobs with 13 pre-existing warnings. Kernel replay covered 966 modules and the separate child regression. All 4,012 distinct audit queries ran, including the 29 new public theorems. The independent dependency walk visited 36,018 declarations from 30,220 roots and reported only propext, Classical.choice and Quot.sound.

The [transition regression](checks/SATChild.lean) agreed in interpreted and native runs. The two visitors accept every live child or compare the parent and child root bits for inequality. The four-slot case exhausts all live vectors, parent masks and prefix lengths with inverted earlier bits. The 16- and 64-slot cases sample those inputs. Across 748 calls, 612 returned true and 136 returned false. Each execution mode took 795,052 simulated transitions. Each call checked the bound, the final head at −3 and equality of all 128 array cells. Another 32 paired membership queries took 41,600 transitions per execution mode. They check both signed atom descriptors over all ordered pairs of two-bit masks using an asymmetric predicate. These tests exercise the controller and queries independently of vote matching.

## Supplied SAT successor search

17 December 2026 · [Blocks 808–818](https://github.com/david-arruga/atl-lean-formalization/commit/5635305728ed4500562c2144b18e802c1bd7b3f0) · [Event model and clock](docs/satisfiability-upper-bounds.md#encoded-successor-search)

[SATVoteTape.correct](ATL/Complexity/SATVoteTape.lean) equates the encoded successor search at any live parent with survivesNext for a vector of the prescribed length. [SATVoteBound.budget](ATL/Complexity/SATVoteBound.lean) bounds abstract events per parent on positive signatures. The [machine theorem](ATL/Complexity/SATPruneBound.lean) still requires restoring successor and witness tests with bounded transition counts.

| Blocks | Checked result |
|---|---|
| 808–810 | Ordered next slots, bijective digit enumeration, collective residue and signed votes |
| 811–813 | Both matching guards, child existence and universal profile search |
| 814 | Compiled parent, old live vector and dense children |
| 815–816 | Binary register order, padding and a conditional loop clock |
| 817–818 | Exact eager event count and input bound |

Lean 4.33.1 completed 959 incremental build jobs with 13 pre-existing warnings. Kernel replay covered 957 modules plus the separate vote regression. All 3,983 distinct audit queries ran, including the 44 new public theorems. The independent dependency walk visited 35,878 declarations from 30,083 roots and reported only propext, Classical.choice and Quot.sound.

[Regression](checks/SATVote.lean) output agreed between the Lean interpreter and the native executable on eight fixtures. The 68,672 singleton comparisons include repeated samples on small closures. Of these, 44,224 succeeded and 24,448 failed. Both searches also agreed with the reference at 176 live parents with inverted earlier output bits. The cases include no slots, all four two-player coalitions, nested X, G and U.

## Supplied SAT elimination rounds

17 December 2026 · [Blocks 790–807](https://github.com/david-arruga/atl-lean-formalization/commit/639c79c9362220050c17e52803563ae17ec7034f) · [Cost model](docs/satisfiability-upper-bounds.md#fixed-slot-elimination)

[SATIteration.decision](ATL/Complexity/SATIteration.lean) proves fixed-slot elimination agrees with supplied SAT for positive signatures. [SATPruneMachine.acceptance](ATL/Complexity/SATPruneMachine.lean) implements the final root test on a supplied vector. [SATPruneBound.sufficient](ATL/Complexity/SATPruneBound.lean) proves the EXPTIME upper bound conditional on a restoring row test with a single-exponential clock. The strategic successor and eventuality tests remain machine obligations.

| Blocks | Checked result |
|---|---|
| 790–793 | Extra pruning rounds preserve a fixed list. Scattering the decisions preserves slot identities, dense order and the final answer. |
| 794–798 | Processed cells store two versions. Cursor operations preserve the old vector. A reverse pass installs the new one and reports any change. |
| 799–802 | The mask and vector advance together. An unchanged round stops the loop. Each changing round removes at least one live slot. |
| 803–804 | The first occupied mask bit tests root membership. A final clearing pass reports whether a live root occurred. |
| 805–807 | Composition accounts for input preparation, all rounds and final acceptance. The remaining row contract splits into NextTest and WitnessTest. |

Lean 4.33.1 completed 948 incremental build jobs with 13 pre-existing warnings. Replay covered 946 modules and the separate bank check. The audit covered 3,939 distinct queries, including all 71 new public theorems. The independent dependency walk visited 35,699 declarations from 29,926 roots and found only propext, Classical.choice and Quot.sound.

The [regression](checks/SATBankRound.lean) exercises all 16 four-bit vectors with constant keep and delete tests, repeated deletion through stabilization, and actual root acceptance. It checks old-bit visibility at every prefix. Five additional inputs compare the functional rounds and survivors with the reference and run physical acceptance on the supplied survivor vector. The native and interpreted executions agree. Constant tests isolate the controller. They do not implement strategic pruning.

| Formula | Local rows | Survivors | Acceptance | Root test ticks |
|---|---:|---:|---|---:|
| p | 2 | 2 | True | 190 |
| ¬(p ∨ ¬p) | 2 | 2 | False | 1,458 |
| ¬⟨⟨A⟩⟩X(p ∨ ¬p) | 4 | 2 | False | 12,386 |
| ⟨⟨A⟩⟩G p | 4 | 4 | True | 10,754 |
| ⟨⟨A⟩⟩(p U p) | 4 | 4 | True | 11,266 |

Here A is the sole player’s coalition. The tick counts cover the final root test on the supplied vector. They exclude the functional reference computation.

## Supplied SAT local type vector

17 December 2026 · [Blocks 770–789](https://github.com/david-arruga/atl-lean-formalization/commit/b3370bacb7f98494874e53dc852a9de819f08d0f) · [Cost model](docs/satisfiability-upper-bounds.md#constructing-the-local-type-vector)

[SATBuildTypes.complete](ATL/Complexity/SATBuildTypes.lean) constructs the indexed local type vector within $2^{11B+36}$ single-tape transitions from binary input. Its halt bit reports well-formedness. [SATTypeRead.exact_types](ATL/Complexity/SATTypeRead.lean) identifies the decoded rows with the ordered reference types. The clock stops before elimination.

| Blocks | Checked result |
|---|---|
| 770–773 | SATPacked, SATQueryTape, SATQueryCell and SATQueryLogic decode sparse slots and compose restoring tests. |
| 774–777 | SATQueryGroup, SATQueryMotion, SATQuerySweep and SATMembership search selected payloads, including duplicate sources. |
| 778–781 | SATSibling, SATLocalRead, SATLocalBranch and SATLocalCases locate operands and implement the four local conditions. |
| 782–784 | SATLocalNode, SATLocalSweep and SATLocalFilter dispatch on tags and restore the delimiter on either answer. |
| 785–787 | SATTypeBits, SATTypeWriter and SATTypeLoop record every decision and advance past rejected candidates. |
| 788–789 | SATTypeRead and SATBuildTypes establish exact decoding, binary-input construction and a continuation rule. |

Lean 4.33.1 completed 931 incremental build jobs with 13 pre-existing warnings. Replay covered 929 modules and the separate local type check. The audit covered 3,868 distinct queries, including all 73 new public theorems. The independent dependency walk visited 35,307 declarations from 29,559 roots and found only propext, Classical.choice and Quot.sound.

The [regression](checks/SATBuildTypes.lean) runs the full machine on an atom and checks the four-bit vector, including a rejected first candidate followed by two accepted candidates. It also exercises local tests for negation, repeated disjuncts, G and strong U with a pre-existing three-bit output prefix, and rejects four malformed words. The native and interpreted executions agree. Each successful parsing or local test run checks the return cursor and all 256 cells of the diagnostic array, including on local rejection.

## Supplied SAT candidate masks

17 December 2026 · [Blocks 754–769](https://github.com/david-arruga/atl-lean-formalization/commit/6ad5e97c5df68789aa519b1cae72e94ef1df6b03) · [Cost model](docs/satisfiability-upper-bounds.md#enumerating-candidate-masks)

[SATEnumerate.complete](ATL/Complexity/SATEnumerate.lean) covers validation, table construction and the full mask cycle with an idle consumer within $2112(B+5)^7 + 2^{4B}(2B+9)$ transitions. [SATMaskTypes](ATL/Complexity/SATMaskTypes.lean) identifies the intermediate masks with all subsets in order and proves that the encoded local filter yields exactly the type list. Its comparison count excludes tape access and output storage.

| Blocks | Checked result |
|---|---|
| 754–757 | SATChoices, SATMaskCounter, SATMaskTrace and SATMaskLoop establish subset order, the contiguous reference counter, carry traces and restoration. |
| 758–760 | SATObligation, SATRowScan and SATCandidateTable implement the encoded local tests and bound comparison events. |
| 761–763 | SATChunk, SATCanvas and SATSpan pack up to four membership bits per address and prove the capacity equals the closure length. |
| 764–766 | SATSparseCarry, SATTableCounter and SATTableLoop traverse the actual compiler output and charge every mask, including overflow. |
| 767–769 | SATCounterLayout, SATEnumerate and SATMaskTypes connect binary input, the consumer interface, the intermediate subsets and the functional type list. |

Lean 4.33.1 completed 911 incremental build jobs with 13 pre-existing warnings. Replay covered 909 modules and the separate mask check. The audit covered 3,795 distinct queries, including all 67 new public theorems. The independent dependency walk visited 34,878 declarations from 29,138 roots and found only propext, Classical.choice and Quot.sound.

The [regression](checks/SATMaskTypes.lean) compares 1,628 intermediate masks from seven compiled tables against the ordered subset lists. It checks every return address, step count, overflow decision and final tape, then compares local labels with the reference types. Two binary-input executions took 1,065 and 14,716 ticks. Four malformed inputs were rejected. Native and interpreted results agreed. The 256-cell test array is specific to the regression.

## Supplied SAT closure tables

17 December 2026 · [Blocks 742–753](https://github.com/david-arruga/atl-lean-formalization/commit/35e3dc5bf6e8984d2d80f73acc4ef17120fbe501) · [Cost model](docs/satisfiability-upper-bounds.md#writing-the-ordered-closure-table)

[SATCompileRows.complete](ATL/Complexity/SATCompileRows.lean) rejects malformed words or writes the ordered closure descriptor table within 2,112(B+5)⁷ transitions from binary input. The machine returns to −3. [SATRowInterface.expands](ATL/Complexity/SATRowInterface.lean) recovers the closure from the tape and B. The clock covers writing the table. Consumers must pay for reading or expanding it.

| Blocks | Checked result |
|---|---|
| 742–743 | SATVariant and SATGroupTest read legal variants and skip inapplicable comparisons. |
| 744–745 | SATVisit and SATPrior install pins, search earlier groups and return to the anchor on both exits. |
| 746–747 | SATStable and SATKeep identify the earliest descriptor for every word and decide its output bit. |
| 748–750 | SATStamp, SATMarkSweep and SATLayout write four bits per constructor and preserve the original tape. |
| 751–753 | SATReadRows, SATCompileRows and SATRowInterface establish ordered recovery, a seventh-degree clock and a continuation rule. |

Lean 4.33.1 completed 895 incremental build jobs with 13 pre-existing warnings. Replay covered 893 modules and the separate closure table check. The audit covered 3,728 distinct queries, including all 52 new public theorems. The independent dependency walk visited 34,456 declarations from 28,741 roots and found only propext, Classical.choice and Quot.sound.

The [regression](checks/SATCompileRows.lean) checks all 1,023 words of length zero through nine against the parser. Four are well formed and 1,019 are rejected. It also checks seven valid inputs and seven malformed words. The seven valid cases include an unsatisfiable formula, repeated subtrees, a double negation, explicit and generated continuations with equal or different masks, and strong until. Native and interpreted executions agree on the seven tick counts (966, 14,421, 48,203, 124,801, 86,903, 35,085 and 59,546). Each valid case checks the final head and every cell of a 256-cell test array against the specified tape. The array limit applies only to the diagnostic.

## Supplied SAT entry comparisons

17 December 2026 · [Blocks 732–741](https://github.com/david-arruga/atl-lean-formalization/commit/77e83020ad34b5c245c86f09bcc44e159a1e690d) · [Cost model](docs/satisfiability-upper-bounds.md#comparing-generated-entries)

[SATRetain.ordered](ATL/Complexity/SATRetain.lean) recovers the ordered closure by keeping the earliest descriptor for each emitted word. [SATEntryTest.call](ATL/Complexity/SATEntryTest.lean) compares two entries on the classified tape in at most 84(B+5)⁵ + 8B² + 107B + 227 transitions, given both address pins and variant choices. It restores the tape. Selecting the pairs and recording the retained entries still need machine proofs.

| Blocks | Checked result |
|---|---|
| 732–733 | SATVirtual and SATRetain establish the expansion order, linear descriptor count and first occurrence across variants. |
| 734–736 | SATSite, SATRoute and SATWindow locate children and compare intervals without disturbing persistent pins. |
| 737–739 | SATLiteral, SATMask and SATGuard check constructor tags, coalition bits and child words. |
| 740–741 | SATDispatch and SATEntryTest cover every variant pair on the physical tape. |

Lean 4.33.1 completed 883 incremental build jobs with 13 pre-existing warnings. Replay covered 881 modules and the separate entry comparison check. The audit covered 3,676 distinct queries, including all 49 new public theorems. The independent dependency walk visited 34,017 declarations from 28,408 roots and found only propext, Classical.choice and Quot.sound.

The [regression](checks/SATEntryTest.lean) ran 361 ordered comparisons across five inputs. Native and interpreted executions agreed on all answers, the 14 matches between distinct descriptors and the maximum tick counts per input (2,219, 11,310, 5,752, 4,813 and 8,254). Each run checked the head range and every cell of a 256-cell test array. The theorem quantifies over the full tape.

## Supplied SAT first occurrences

17 December 2026 · [Blocks 716–731](https://github.com/david-arruga/atl-lean-formalization/commit/15af47f8e8660e6c8f002e65e27894443c98ae5c) · [Cost model](docs/satisfiability-upper-bounds.md#first-occurrences-on-one-tape)

[SATClassify.complete](ATL/Complexity/SATClassify.lean) classifies first occurrences of original subformulas from raw input within 91(B+5)⁷ steps. The head exits at −3 on success. [SATRepresentatives.recover_eq](ATL/Complexity/SATRepresentatives.lean) justifies expanding only first occurrences. This readback remains outside the machine clock.

| Blocks | Checked result |
|---|---|
| 716–719 | SATPins, SATSeek, SATPair and SATEqual compare intervals with independent cursors and exclusive ends. |
| 720–722 | SATClear, SATLocate and SATCompare charge both endpoint calls, comparison and cleanup. |
| 723–726 | SATTracks, SATTrial, SATEarlier and SATFresh select earlier occurrences and restore the cursor after success or failure. |
| 727–729 | SATFlags, SATPhysical and SATDistinct record every first occurrence from an ordinary binary word. |
| 730–731 | SATRepresentatives and SATClassify connect the flags to ordered closure recovery and a seventh-degree bound. |

Lean 4.33.1 completed 873 incremental build jobs with 13 pre-existing warnings. Replay covered 871 modules plus the separate comparison and classification check. The audit covered 3,627 distinct queries, including all 59 new public theorems. The independent dependency walk visited 33,629 declarations from 28,030 roots and found only propext, Classical.choice and Quot.sound.

[Regression](checks/SATClassify.lean) executed the transition functions with a checked 256-cell array for small inputs. Native and interpreted results agreed for 96 ordered pairs, of which 34 were equal, and seven malformed inputs. The six successful full classifications took 767, 5,872, 6,610, 35,346, 65,385 and 22,262 ticks. The fixtures include both orders of nested intervals, coinciding starts and ends, unequal masks, duplicated subtrees and a continuation already present in the input. The array limit is local to this diagnostic.

Additional native checks executed all 75 formulas of depth at most one with two players and three atoms. The flags agreed with a forward list of previously seen subtrees and the recovered closure agreed with the original enumeration (725,780 total ticks). Of the 1,023 words of length zero through nine, exactly the four expected inputs reached the valid exit (22,391 total ticks). A direct Machine.tick run on the eight-bit atom also reached the same successful exit in 767 ticks.

## Supplied SAT subtree endpoints

17 December 2026 · [Block 715](https://github.com/david-arruga/atl-lean-formalization/commit/ddc4b4dfc55677f1391fd2596a35540831c63c36)

[SATEnd.prepared](ATL/Complexity/SATEnd.lean) locates the exclusive end of any marked subtree in at most 42(B+5)⁵ steps from its start. The scan restores both tracks. The caller must pay for selecting the start and moving between calls.

Lean 4.33.1 completed 857 incremental build jobs with 13 pre-existing warnings. Replay covered 855 modules plus the separate endpoint check. The audit covered 3,568 distinct queries. The independent dependency walk visited 33,156 declarations from 27,613 roots and found only propext, Classical.choice and Quot.sound.

[Endpoint regression](checks/SATEnd.lean) called the reader at all 25 constructor positions across five prepared inputs. Ten queries reached a later mark and fifteen reached the end blank. The expected addresses were specified independently. Each query reused the preceding output tape and checked all visited cells against the original. Native and interpreted executions agreed on the summed query times of 3,075, 8,985, 12,714, 6,932 and 17,119 ticks. The harness placed the head at each start.

An additional native comparison used every formula of depth at most one with two players and three atoms (75 inputs), plus nine nested formulas with player counts 1, 3 and 5 and atom counts 2, 5 and 9. The 264 calls agreed with SATIntervals.stop, including 81 internal boundaries. This comparison used the reference positions and endpoints, while the five fixtures above used manually specified offsets.

## Supplied SAT closure words

17 December 2026 · [Block 714](https://github.com/david-arruga/atl-lean-formalization/commit/2aa580a1f55d18c54b5ff0096f070ecbadb75c72)

[SATIntervals](ATL/Complexity/SATIntervals.lean) identifies each marked subtree and compares syntax at a common signature. [SATReadback.prepared](ATL/Complexity/SATReadback.lean) reconstructs the ordered closure from the first successful halt by a separate function. The machine time for that function remains open.

Lean 4.33.1 completed 853 incremental build jobs with 13 pre-existing warnings. Replay covered 851 modules plus the separate closure check. The audit covered 3,559 distinct queries. The independent dependency walk visited 33,111 declarations from 27,569 roots and found only propext, Classical.choice and Quot.sound.

[Regression](checks/SATReadback.lean) inspected the actual prepared tape. Interpreted and native executions agreed on 18 start/end pairs across four inputs. Nested negation, repeated next, an explicit copy of a generated continuation and unequal masks on nested until and always gave 4, 10, 16 and 12 raw entries and 3, 6, 8 and 10 distinct entries respectively.

An additional native comparison used all 28,803 formulas of depth at most two with two players and three atoms (atoms have depth zero). Starting with three atoms, each layer of size n gives 3 + 9n + 5n² trees at the next depth bound. For each tree, reading the specified SATIndex.result tape and removing duplicates agreed with the original ordered closure. The totals were 465,174 raw and 402,039 retained words. This comparison used the specified tape directly, while the four regression cases above ran the preparation machine.

## Supplied SAT indexing

17 December 2026 · [Block 713](https://github.com/david-arruga/atl-lean-formalization/commit/9e7eb9094a1b73d0ae6b47bbedc2719a8e35adf3)

[SATPrepare.complete](ATL/Complexity/SATPrepare.lean) validates and indexes supplied SAT inputs in at most 89(B+5)⁵ tape steps. [SATMarks](ATL/Complexity/SATMarks.lean) proves exact constructor marks, bit preservation and a linear reverse traversal. Closure construction and elimination still require machine costs.

Lean 4.33.1 completed 850 incremental build jobs with 13 pre-existing warnings. Replay covered 848 modules plus the separate indexing check. The audit covered 3,542 distinct queries. The independent dependency walk visited 32,993 declarations from 27,455 roots and found only propext, Classical.choice and Quot.sound.

[Machine regression](checks/SATPrepare.lean) gave identical native and interpreted results. The four words used 730, 6,518, 6,486 and 3,985 preparation steps. Their reverse traversals took exactly 16, 50, 50 and 35 steps. The test compares the marks to explicit offsets, checks every visited cell after preparation and traversal, and requires rejection of nine invalid inputs.

## Supplied SAT validation

17 December 2026 · [Block 712](https://github.com/david-arruga/atl-lean-formalization/commit/b94adc15ca69cb25c39bc9115a2b5ab75628641d)

[SATValidation.validates](ATL/Complexity/SATValidation.lean) checks a supplied signature and one complete tree in at most 43(B+5)⁵ tape steps for any B-bit input. Its transfer theorem reduces SAT-009 to a bounded continuation on valid words. Type construction and elimination still require machine costs.

Lean 4.33.1 completed 847 incremental build jobs with 13 pre-existing warnings. Replay covered 845 modules plus the separate validation check. The audit covered 3,528 distinct queries. The independent dependency walk visited 32,942 declarations from 27,404 roots and found only propext, Classical.choice and Quot.sound.

[Machine regression](checks/SATValidation.lean) compared interpreted and native execution. Of all 1,023 words of length zero through nine, exactly four were valid. The largest observed time in this family was 417 ticks. Separate fixtures covered all six constructors, 103 strict prefix cuts, 12 trailing-bit cases and five malformed bodies. The checks inspect the header cursor, final cursor and visited tape cells on successful calls.

## Supplied SAT matching

17 December 2026 · [Block 711](https://github.com/david-arruga/atl-lean-formalization/commit/caf587595478015eb0a5a001afc6620c95da618f)

[SATInput](ATL/Complexity/SATInput.lean) bounds the unary headers, constructor tags and distinct voting masks together. [SATMatching.encoded](ATL/Complexity/SATMatching.lean) bounds the counted schedule by 2^(7B) candidate/profile tests on B-bit words. SAT-009 remains partial. No machine time is assigned to parsing, table construction or the inside of a test.

Lean 4.33.1 completed an incremental build of 844 jobs with 13 existing warnings. Replay covered 842 modules and the separate SAT check. The audit covered 3,514 distinct queries. The independent dependency walk visited 32,889 declarations from 27,351 roots and found only propext, Classical.choice and Quot.sound.

[Regression](checks/SATMatching.lean) ran six valid inputs and seven rejections. An atom with seven unused names and a Boolean contradiction both charged zero matches. Duplicating the same next formula kept one slot and 18 tests. Negative G and positive U charged 34 and 24. Zero players parsed syntactically but failed signature validation.

## Indexed time checkpoint

16 December 2026 · [1960a261](https://github.com/david-arruga/atl-lean-formalization/commit/1960a261d9f7db1ff983d364d21ba2ef8f7900cd) · [Theorem guide and source comparison](docs/ahk52.md)

**Blocks 689–710.** [AHK52.modelChecking_linear](ATL/Complexity/AHK52.lean) gives one constant for every indexed presentation under fixed operation prices. [The dense result](ATL/Complexity/ModelCheckingDense.lean) covers preparation and gives a product bound for bounded signatures. [The alphabet example](ATL/Complexity/DenseAlphabet.lean) separates eager label conversion from indexed queries. MC-005 is proved in the indexed model. The change concerns one catalogue entry. Native runtime and physical memory management are separate questions.

**Verification.** Lean 4.33.1 completed 842 jobs from an empty build directory. All 13 warnings match the baseline. Replay covered 839 project modules plus ATL. [Audit.lean](Audit.lean) and a separate query-only run agreed on all 3,503 axiom queries. All 60 new theorems were checked again separately. The per-declaration scan covered 27,279 roots. The independent [kernel dependency walk](checks/KernelDependencies.lean) visited 32,805 declarations and found only propext, Quot.sound and Classical.choice.

**Experiments.** Each new diagnostic replayed and produced identical summaries in interpreted and native execution.

| Diagnostic | Inputs and observations |
|---|---|
| [ActiveOracle](checks/ActiveOracle.lean) | All 256 binary two-player two-state successor tables. Compared nested X under G and U with independent forcing tests. All 8,192 bits across 4,096 calls agreed, including 3,684 true. |
| [ActiveMixed](checks/ActiveMixed.lean) | Compared the indexed query with dense execution and reference outputs. Six forced cases plus 360 other vectors across 40 masks, 1,746 entries and 676 true bits. Each indexed call failed one tick short. |
| [ActivePrices](checks/ActivePrices.lean) | Thirty queries across six constructors. With one forced loop a single atom took 34 indexed steps in all five layouts. Dense steps rose from 68 to 576 with 128 players, or to 703 with 129 propositions. The selected weighted indexed cost was 80 for each atom. |
| [NinePorts](checks/NinePorts.lean) | Tested all nine ports, address zero and both endpoints at inclusive limits 0, 1, 3, 7 and 15. Checked 27,621 values after a store and a load, including the frame outside the addressed cell. |

The interpreted regressions LabelLayout, LabelScale, FrontierShapes, TreeLayout, TreeOperands, MenuIdentity and MenuScan also compiled, replayed and passed. Follow the [standard audit](docs/audit-2026-12-13.md#reproduction), then run the checks below. For native runs use the [C build recipe](docs/staged-predecessor.md#reproducing-the-native-diagnostic) with the combined import closures of ATL.Complexity.ModelCheckingDense and ATL.Complexity.FiniteInstruction.

```sh
lake env lean checks/KernelDependencies.lean
mkdir -p .lake/build/lib/lean/checks
for test in ActiveMixed ActiveOracle ActivePrices NinePorts; do
  lake env lean -o .lake/build/lib/lean/checks/$test.olean checks/$test.lean
  lake env leanchecker -v checks.$test
  lake env lean --run checks/$test.lean
done
```

## Label access checkpoint

16 December 2026 · [c1c217a5](https://github.com/david-arruga/atl-lean-formalization/commit/c1c217a5d1a35ecf6b0a1a4d6d1cc538fba03d5e) · [Cost derivation and assumptions](docs/label-addressing.md)

**Blocks 660–688.** [LabelTraffic](ATL/Complexity/LabelTraffic.lean) counts decoded loads. [LabelTime](ATL/Complexity/LabelTime.lean) compares first halts from syntax. [LabelConvert](ATL/Complexity/LabelConvert.lean) proves conversion and the exterior frame. [LabelBootAnswer](ATL/Complexity/LabelBootAnswer.lean) includes conversion, compilation, evaluation and projection under one clock. The [pending subtree bound](docs/compiler-stack.md) holds at every tick and is attained for every positive size. MC-005 remains partial.

**Verification.** Lean 4.33.1 completed 820 jobs from an empty build directory. All 13 warnings match the baseline. Replay covered 817 project modules plus ATL. [Audit.lean](Audit.lean) checked 3,443 distinct axiom queries including the 69 new theorems, also checked separately. A scan of 26,705 declarations and an independent [kernel dependency walk](checks/KernelDependencies.lean) over 32,231 declarations found only propext, Quot.sound and Classical.choice.

**Experiments.** All five diagnostics replayed and produced identical summaries in interpreted and native runs.

| Diagnostic | Inputs and observations |
|---|---|
| [LabelLayout](checks/LabelLayout.lean) | All 689 Boolean matrices up to 3 by 3 including empty dimensions. Timed conversion, compared 5,506 live words and checked three sentinels per run. Transposed indexing caused 1,808 mismatches. |
| [LabelMixed](checks/LabelMixed.lean) | Six forced formulas and 360 other vectors over 40 masks. Checked both clock differences and answers. The latter vectors had 1,746 entries and 676 true bits. |
| [LabelOracle](checks/LabelOracle.lean) | After preparing the flat bank and menus, replaced nested labels and menus with dummy values. Independent conditions for nested X under G or U agreed for 256 games, 4,096 queries and 8,192 bits, with 3,684 true. |
| [LabelScale](checks/LabelScale.lean) | Sixteen runs over q in 1, 3, 8, 16 with two columns and up to three atom occurrences. One tick short failed in every case. At q=16 the three-occurrence run took 1,191 ticks against 885 for the column version. |
| [FrontierShapes](checks/FrontierShapes.lean) | All 1,374 ordered unary and binary shapes up to ten nodes using X and U. Thirty attained the size bound. At 129 nodes the left, right and unary families reached 65, 2 and 1 handles respectively. |

A separate [native access experiment](docs/label-addressing.md#native-access-experiment) compared partial application with a terminal-state match. The temporary variant compiled and replayed. Matching once per game reduced calls to LabelPack.tick from 331,776 to 6,912 on the same oracle, with all answers preserved. This is a generated-code observation.

The earlier formula, menu, writer, worklist, X, graph, sparse, validation, predecessor, transfer and successor regressions passed. The validator rejected 199 cuts and accepted 44 of 199 single-bit flips. RootEmission compiled. ProposalOrigin and RowOverwrite replayed.

Follow the [standard audit](docs/audit-2026-12-13.md#reproduction), then run the checks below. For native runs use the [C build recipe](docs/staged-predecessor.md#reproducing-the-native-diagnostic) with the combined import closures of ATL.Complexity.LabelBootAnswer, ATL.Complexity.TreeMeasured and ATL.Complexity.TreeFrontierSharp.

```sh
lake env lean checks/KernelDependencies.lean
mkdir -p .lake/build/lib/lean/checks
for test in FrontierShapes LabelLayout LabelMixed LabelOracle LabelScale; do
  lake env lean -o .lake/build/lib/lean/checks/$test.olean checks/$test.lean
  lake env leanchecker -v checks.$test
  lake env lean --run checks/$test.lean
done
```

## Formula fetch checkpoint

16 December 2026 · [22a54b27](https://github.com/david-arruga/atl-lean-formalization/commit/22a54b278845cdf95b197dad5c3fe0bcaaf818f8) · [Cost derivation and assumptions](docs/formula-fetch.md)

**Blocks 633–659.** [TreeCompile](ATL/Complexity/TreeCompile.lean) emits a prefix program with explicit masks. [PrefixUntil.operands](ATL/Complexity/PrefixUntil.lean) verifies operand order, and [TreeMeasured.difference](ATL/Complexity/TreeMeasured.lean) compares first halts. [TreeAnswer](ATL/Complexity/TreeAnswer.lean) covers the entire grammar under a single clock. [TreeSeparation](ATL/Complexity/TreeSeparation.lean) isolates the cost of copying one mask. MC-005 remains partial.

**Verification.** Lean 4.33.1 completed 791 jobs from an empty build directory. All 13 warnings match the baseline. Replay covered 788 project modules plus ATL. [Audit.lean](Audit.lean) checked 3,374 distinct axiom queries including 75 new theorems, also checked separately. A scan of 25,587 declarations and an independent [kernel dependency walk](checks/KernelDependencies.lean) over 31,112 declarations found only propext, Quot.sound and Classical.choice.

**Experiments.** Each new diagnostic replayed and gave matching interpreted and native summaries.

| Diagnostic | Inputs and observations |
|---|---|
| [TreeLayout](checks/TreeLayout.lean) | All 255 masks for zero through seven players on a tree with repeated subexpressions. Checked 2,295 live addresses, 765 exterior addresses, mask tails, exact compile time and a clock one tick short. |
| [TreeMixed](checks/TreeMixed.lean) | Six forced formulas and 360 other vectors across 40 masks. Checked the first-halt difference and agreement of both tree paths with the reference evaluators. The latter vectors had 1,746 entries and 676 true bits. |
| [TreeOracle](checks/TreeOracle.lean) | All 256 binary two-player two-state tables with nested X under G or U. Independent conditions agreed on 8,192 bits across 4,096 calls, with 3,684 true. |
| [TreeOperands](checks/TreeOperands.lean) | Exchanging both atom payloads of strong U changed 32 of 64 bits on two loops. There were 16 cases of a true goal at a false guard. |
| [TreeScale](checks/TreeScale.lean) | On one forced loop, increasing players from 1 to 128 increased compilation from 17 to 525 ticks. Prepared program evaluation took 147 ticks throughout. Both compiler and combined calls rejected a clock one tick short. |

The earlier menu, writer, worklist, X, graph, sparse, validation, predecessor, transfer and successor regressions passed. The validator rejected 199 cuts and accepted 44 of 199 single-bit flips. RootEmission compiled. ProposalOrigin and RowOverwrite replayed.

Follow the [standard audit](docs/audit-2026-12-13.md#reproduction), then run the checks below. For native runs use the [C build recipe](docs/staged-predecessor.md#reproducing-the-native-diagnostic) with the import closure of ATL.Complexity.TreeMeasured.

```sh
lake env lean checks/KernelDependencies.lean
mkdir -p .lake/build/lib/lean/checks
for test in TreeLayout TreeMixed TreeOperands TreeOracle TreeScale; do
  lake env lean -o .lake/build/lib/lean/checks/$test.olean checks/$test.lean
  lake env leanchecker -v checks.$test
  lake env lean --run checks/$test.lean
done
```

## Menu preparation checkpoint

16 December 2026 · [2f3b509b](https://github.com/david-arruga/atl-lean-formalization/commit/2f3b509bd4fbf3e690f9baa5766a5db7c199ecee) · [Cost derivation and assumptions](docs/menu-preparation.md)

**Blocks 609–632.** [MenuTraffic.exactTransfers](ATL/Complexity/MenuTraffic.lean) counts k menu loads and two stores per active entry. [MenuClock.difference](ATL/Complexity/MenuClock.lean) isolates the increase over the old block model. [MenuAnswer.semantic](ATL/Complexity/MenuAnswer.lean) evaluates every formula starting from the dense table and compiled instruction array. [MenuSeparation.exceeds](ATL/Complexity/MenuSeparation.lean) excludes a player-independent multiple of mN for this dense scan. [MenuReuse.all](ATL/Complexity/MenuReuse.lean) proves 469mN sufficient after preparation. MC-005 remains partial.

**Verification.** Lean 4.33.1 completed 764 jobs from an empty build directory. All 13 warnings match the baseline. Replay covered 761 project modules plus ATL. [Audit.lean](Audit.lean) checked 3,299 distinct axiom queries including 70 new theorems, also checked separately. A scan of 24,413 declarations and an independent [kernel dependency walk](checks/KernelDependencies.lean) over 29,936 declarations found only propext, Quot.sound and Classical.choice.

**Experiments.** Each new diagnostic replayed and gave matching interpreted and native summaries.

| Diagnostic | Inputs and observations |
|---|---|
| [MenuScan](checks/MenuScan.lean) | All 1,093 rows of zero to six players with radices one to three. Checked absolute read order, 6,015 menu reads, 8,020 directory stores, row lengths, clocks, dirty tails and a neighbouring handle. |
| [MenuMixed](checks/MenuMixed.lean) | Six forced formulas and 360 other truth vectors across 40 masks. Checked the clock difference and agreement after replacing the query menus by forced ones. The latter vectors had 1,746 entries and 676 true bits. |
| [MenuOracle](checks/MenuOracle.lean) | One cache per binary two-player two-state table. The 4,096 nested queries combined G or U with X for the complementary coalition. Independent conditions agreed on all 8,192 bits, with 3,684 true. |
| [MenuScale](checks/MenuScale.lean) | Four forced loops and two negations over an atom. Doubling players from 1 to 64 raised setup from 41 to 1,049 ticks. Each query took 130 ticks. Clocks one tick short failed. |
| [MenuIdentity](checks/MenuIdentity.lean) | Swapping the sole active player left the ordered successors unchanged. Using the old cache instead of a fresh one changed 8 of 16 bits, exactly as predicted by the two ownership tests. |

Earlier indexed writer, worklist, X, graph, sparse, validation, predecessor, transfer and successor regressions passed. The validator rejected 199 cuts and accepted 44 of 199 single-bit flips. RootEmission compiled. ProposalOrigin and RowOverwrite replayed.

Follow the [standard audit](docs/audit-2026-12-13.md#reproduction), then run the checks below. For native runs use the [C build recipe](docs/staged-predecessor.md#reproducing-the-native-diagnostic) with the import closure of ATL.Complexity.MenuTraffic.

```sh
lake env lean checks/KernelDependencies.lean
mkdir -p .lake/build/lib/lean/checks
for test in MenuScan MenuMixed MenuOracle MenuScale MenuIdentity; do
  lake env lean -o .lake/build/lib/lean/checks/$test.olean checks/$test.lean
  lake env leanchecker -v checks.$test
  lake env lean --run checks/$test.lean
done
```

## Indexed writer checkpoint

16 December 2026 · [a7a98f47](https://github.com/david-arruga/atl-lean-formalization/commit/a7a98f4732ebea0217ca7d93f7f269b37ca9cb3b) · [Cost derivation and assumptions](docs/indexed-writer.md)

**Blocks 587–608.** The writer now executes explicit guard, width, traversal and row-exit programs. It reuses arbitrary old frames. [RowTraffic.exactTransfers](ATL/Complexity/RowTraffic.lean) counts endpoint stores and conditional successor reads, independently of final bank agreement. The [integrated evaluator](ATL/Complexity/IndexedAnswer.lean) returns the semantic truth region under a mixed transition bound. [IndexedBounds.interval](ATL/Complexity/IndexedBounds.lean) isolates qk preparation work. MC-005 remains partial.

**Verification.** Lean 4.33.1 completed 740 jobs from empty build directories, including a separate build from the staged source tree. Both builds had the same 13 existing warnings. Replay covered 737 project modules plus ATL. [Audit.lean](Audit.lean) checked 3,229 distinct axiom queries including 40 new theorems, also checked separately. A scan of 23,578 declarations and an independent [kernel dependency walk](checks/KernelDependencies.lean) over 29,100 declarations found only propext, Quot.sound and Classical.choice.

**Experiments.** All five diagnostics replayed and gave matching interpreted and native summaries.

| Diagnostic | Inputs and observations |
|---|---|
| [IndexedBanks](checks/IndexedBanks.lean) | All 256 binary two-player two-state tables, four masks and four guards. Direct arithmetic checked 65,536 ordered endpoint pairs and 12,288 sentinel pairs across 4,096 runs with dirty frames. |
| [IndexedTruth](checks/IndexedTruth.lean) | The entire indexed driver agreed on 49,152 X, G and U bits with 25,280 true. The two-state oracle uses direct Boolean conditions on four profiles. It covers every binary table, mask, goal and applicable guard. |
| [IndexedMixed](checks/IndexedMixed.lean) | Six forced formulas and 360 other vectors across 40 masks, with 1,746 entries and 676 true bits in those vectors. Includes a 32-state chain and heterogeneous menus. |
| [IndexedControl](checks/IndexedControl.lean) | With 64 forced players, 16 loops took 7,381 ticks and a chain took 8,716. Each run had 1,030 writer ticks, 192 endpoint stores, 47 successor reads, 16 guard reads and zero directory loads. Both rejected a clock one tick short and accepted the exact clock. |
| [WalkMutations](checks/WalkMutations.lean) | On a row of radices two and three, the reference passed all eight mask and guard combinations. The first five variants changed effects or termination on 8, 8, 4, 8 and 4 cases. The sixth preserved the tested effects but loaded six unnecessary successors in each of four redirected cases. |

The earlier worklist, X, direct writer, scheduler, exhaustive, graph, sparse, validation, predecessor, transfer and successor regressions passed. Validation rejected all 199 cuts and accepted 44 of 199 single-bit flips. RootEmission compiled. ProposalOrigin and RowOverwrite replayed.

Follow the [standard audit](docs/audit-2026-12-13.md#reproduction), then run the checks below. For native runs use the [C build recipe](docs/staged-predecessor.md#reproducing-the-native-diagnostic) with the combined import closure of ATL.Complexity.IndexedAnswer and ATL.Complexity.RowTraffic.

```sh
lake env lean checks/KernelDependencies.lean
mkdir -p .lake/build/lib/lean/checks
for test in IndexedBanks IndexedControl IndexedMixed IndexedTruth WalkMutations; do
  lake env lean -o .lake/build/lib/lean/checks/$test.olean checks/$test.lean
  lake env leanchecker -v checks.$test
  lake env lean --run checks/$test.lean
done
```

## Strategic worklist checkpoint

16 December 2026 · [9462b91a](https://github.com/david-arruga/atl-lean-formalization/commit/9462b91af4a4721f39f6933929c7b5720177f460) · [Instructions and bounds](docs/strategic-worklist.md) · [Rationale](docs/research-decisions.md#why-keep-two-ordered-indices)

**Blocks 553–586.** [TemporalPath.path](ATL/Complexity/TemporalPath.lean) covers a complete G or strong U call in at most 63V+78E+6q+58 ticks from endpoint banks. This gives 288m+58 for the emitted graph. [BooleanReturn.path](ATL/Complexity/BooleanReturn.lean) bounds each local operation by 9q+11 instructions with an indexed label port. [StrategicAnswer.semantic](ATL/Complexity/StrategicAnswer.lean) recovers the same truth value at every adequate clock. The full driver bound qk+7q+8+(298m+62)ℓ counts mixed transitions. The [access assumptions](docs/strategic-worklist.md#result-and-assumptions) and remaining writer, controller and preparation costs keep MC-005 partial.

**Verification.** Lean 4.33.1 completed 718 jobs from an empty build directory. All 13 warnings match the baseline. The 3,189 distinct queries in [Audit.lean](Audit.lean) include all 67 new theorems, also checked separately. Replay covered 715 project modules and the aggregate ATL. A scan of 22,665 declarations and an independent [kernel dependency walk](checks/KernelDependencies.lean) over 28,187 declarations found only propext, Quot.sound and Classical.choice.

**Experiments.** Each new diagnostic replayed and produced identical summaries in the interpreter and native code.

| Diagnostic | Inputs and observations |
|---|---|
| [DualWork](checks/DualWork.lean) | Six graphs including empty cases, loops, 64 parallel occurrences and a chain. Both index directions preserved order and sentinel slots. All 48 counter calls agreed on marks, pending counts and stack contents. |
| [StrategicTruth](checks/StrategicTruth.lean) | All 256 binary two-player two-state tables with every mask, target and U guard. Independent Boolean conditions agreed on 49,152 X, G and U bits, with 25,280 true. |
| [StrategicMixed](checks/StrategicMixed.lean) | Six forced formulas and 360 other vectors across 40 masks, including simultaneous matching and a 32-state chain. The latter vectors had 1,746 entries and 676 true bits. |
| [StrategicControl](checks/StrategicControl.lean) | With 64 forced players, the full formula on 16 loops or a chain halted at 6,597 or 7,932 ticks. [Instrumented copies](docs/strategic-worklist.md#experiments-and-distinguishing-cases) gave unchanged call counts after 2,048 extra output reads. |
| [WorkMutations](checks/WorkMutations.lean) | Six single-instruction changes in a separate diagnostic. On 320 calls per variant, a stationary stack cursor changed 204 final stacks without changing any of the 640 answer bits. See the [negative controls](docs/strategic-worklist.md#negative-controls). |

The earlier X, direct writer, scheduler, exhaustive, graph, sparse, validation, predecessor, transfer and successor regressions passed. Validation rejected 199 cuts and accepted 44 of 199 single-bit flips. ProposalOrigin and RowOverwrite replayed. RootEmission typechecked.

Follow the [standard audit](docs/audit-2026-12-13.md#reproduction), then run the checks below. For native runs use the [C build recipe](docs/staged-predecessor.md#reproducing-the-native-diagnostic) with the import closure of ATL.Complexity.StrategicAnswer.

```sh
lake env lean checks/KernelDependencies.lean
mkdir -p .lake/build/lib/lean/checks
for test in DualWork StrategicTruth StrategicMixed StrategicControl WorkMutations; do
  lake env lean -o .lake/build/lib/lean/checks/$test.olean checks/$test.lean
  lake env leanchecker -v checks.$test
  lake env lean --run checks/$test.lean
done
```


## Strategic X checkpoint

16 December 2026 · [0e361aef](https://github.com/david-arruga/atl-lean-formalization/commit/0e361aefd7dbc92c576e8d918ee580456acda1c2) · [Instructions and bounds](docs/strategic-next.md) · [Rationale](docs/research-decisions.md#why-expand-x-before-the-counter-worklist)

**Blocks 526–552.** From endpoint banks [NextExecution.path](ATL/Complexity/NextExecution.lean) covers a full X call in at most 24V+36E+18q+18 primitive instructions, including both sweeps and the stack update. The [root copy](ATL/Complexity/RootProjection.lean) uses exactly 5q+4 instructions. [NextAnswer.semantic](ATL/Complexity/NextAnswer.lean) proves all-state correctness for arbitrary nesting. The driver bound qk+7q+8+(148m+22)ℓ counts mixed transitions. The [source comparison](docs/strategic-next.md#the-claim) explains why these results keep MC-005 partial.

**Verification.** Lean 4.33.1 completed 684 jobs from an empty build directory. All 13 warnings match the baseline. The 3,122 distinct queries in [Audit.lean](Audit.lean) include all 61 new theorems, also checked separately. Replay covered 681 modules and the aggregate ATL. A scan of 21,480 declarations and the independent [kernel dependency walk](checks/KernelDependencies.lean) over 27,002 declarations found only propext, Quot.sound and Classical.choice.

**Experiments.** Each new diagnostic replayed and produced identical summaries in the interpreter and native code.

| Diagnostic | Inputs and observations |
|---|---|
| [NextTicks](checks/NextTicks.lean) | First halt at 18, 72, 58, 191, 2,605 and 2,144 instructions on the empty graph, isolated rows, loop, mixed graph, parallel case and chain. Input, child, temporary and result transfers matched the raw edge counts. |
| [NextTruth](checks/NextTruth.lean) | All 256 binary two-player two-state tables, all four masks and all four targets. A direct Boolean oracle agreed on 8,192 bits, with 3,968 true. Dirty storage, nonzero row offsets and outside slots were checked. |
| [NextMixed](checks/NextMixed.lean) | Six forced formulas and 360 other vectors across 40 masks, including simultaneous matching and a 32-state chain. The latter vectors had 1,746 entries and 676 true bits. The output sentinel was preserved. |
| [NextControl](checks/NextControl.lean) | A 16-state chain with 64 players and three nested X calls. First halt at 4,667 mixed transitions. The [instrumented comparison](docs/strategic-next.md#diagnostic-counts) showed unchanged call counts after 2,048 extra output reads. |
| [NextMutations](checks/NextMutations.lean) | Six single-instruction changes and one unmodified control on 64 cases each. Two changes kept all 128 output bits correct while breaking the child access or the top reference. See the [negative controls](docs/strategic-next.md#negative-controls). |

The earlier direct writer, scheduler, exhaustive, graph, sparse, validation, predecessor, transfer and successor regressions passed. Validation rejected 199 cuts and accepted 44 of 199 single-bit flips. ProposalOrigin and RowOverwrite replayed. RootEmission typechecked.

Follow the [standard audit](docs/audit-2026-12-13.md#reproduction), then run the checks below. For native runs use the [C build recipe](docs/staged-predecessor.md#reproducing-the-native-diagnostic) with the import closure of ATL.Complexity.NextAnswer.

```sh
lake env lean checks/KernelDependencies.lean
mkdir -p .lake/build/lib/lean/checks
for test in NextControl NextMixed NextMutations NextTicks NextTruth; do
  lake env lean -o .lake/build/lib/lean/checks/$test.olean checks/$test.lean
  lake env leanchecker -v checks.$test
  lake env lean --run checks/$test.lean
done
```


## Direct writer checkpoint

16 December 2026 · [a4e2d958](https://github.com/david-arruga/atl-lean-formalization/commit/a4e2d9582ba928f96443db99d86c0aced2277b53) · [Execution and costs](docs/direct-endpoints.md) · [Rationale](docs/research-decisions.md#why-interleave-the-endpoint-writes-and-retain-old-bit-rows)

**Blocks 501–525.** The writer starts from packed directories, indexed masks and successor arrays. It produces the exact endpoint banks within 10m+1 transitions. Setup takes q(k+2)+1 transitions. The schedule uses a flat bank of qℓ bits, with references to completed rows. [RegionRoot.semantic](ATL/Complexity/RegionRoot.lean) covers every state. [RegionCharge.accounted](ATL/Complexity/RegionCharge.lean) bounds the mixed bill by qk+3q+1+85mℓ. The [source comparison and remaining obligations](docs/direct-endpoints.md#question-and-source) keep MC-005 partial. These constants describe this construction.

**Verification.** Lean 4.33.1 completed 657 jobs from an empty build directory. All 13 warnings match the baseline. The 3,061 distinct queries in [Audit.lean](Audit.lean) include all 69 new theorems, also checked separately. The kernel replay listed all 654 project modules and the aggregate ATL. A scan of 20,319 declarations and the [direct dependency walk](checks/KernelDependencies.lean) over 25,841 declarations found only propext, Quot.sound and Classical.choice. No new trusted declarations were introduced.

**Revision during testing.** An exploratory run exposed recomputation at bit lookups in the generated C. We stopped that run and its unfinished audit, introduced explicit result storage, inspected the regenerated calls and repeated verification from an empty build. See the [sharing check](docs/direct-endpoints.md#sharing-and-executable-checks).

**Experiments.** Each new diagnostic was replayed and run in the interpreter and as a separate native executable. Their summaries matched. The finite checks complement the general proofs.

| Diagnostic | Inputs | Observations |
|---|---|---|
| [DirectBanks](checks/DirectBanks.lean) | Nonzero initial memory, alternating forced menus, simultaneous matching, loops, repeated edges, varying guards, a chain of 32 states and a direct 64-player forced row | 4,376 ordered edge checks plus sentinel checks at zero and beyond the last slot. Six forced formulas and 360 other vectors across 40 masks agreed. The latter contain 1,746 state bits, including 676 true. |
| [DirectExhaustive](checks/DirectExhaustive.lean) | All 256 binary two-player two-state transition tables, four coalitions, every goal and every U guard | 49,152 X, G and strong U bits agreed with direct Boolean conditions. 25,280 were true. |
| [DirectTrace](checks/DirectTrace.lean) | One state, 64 players and zero through six binary menus at nonadjacent positions | First setup halt at 67 in all seven cases. Writer halts at 6, 14, 29, 58, 115, 228 and 453 for 1 through 64 profiles by powers of two. Both endpoints agree with independent extreme-digit ranks. |

These 64-player runs supply the indexed table directly. The [earlier conversion limit](#indexed-graph-checkpoint) remains separate. SharedSchedule, WordExhaustive, IndexStress, ProposalOrigin and RowOverwrite replayed. RootEmission typechecked. The earlier solver, sparse, validation, predecessor, transfer and successor checks passed again. Validation rejected all 199 cuts and accepted 44 of 199 single-bit flips.

Reproduce the [standard audit](docs/audit-2026-12-13.md#reproduction), then run the following from the repository root. For native runs use the [C build recipe](docs/staged-predecessor.md#reproducing-the-native-diagnostic) with the import closure of ATL.Complexity.RegionCharge.

```sh
lake env lean checks/KernelDependencies.lean
mkdir -p .lake/build/lib/lean/checks
for test in DirectBanks DirectExhaustive DirectTrace; do
  lake env lean -o .lake/build/lib/lean/checks/$test.olean checks/$test.lean
  lake env leanchecker -v checks.$test
  lake env lean --run checks/$test.lean
done
```


## Indexed graph checkpoint

16 December 2026 · [c7a4ae92](https://github.com/david-arruga/atl-lean-formalization/commit/c7a4ae9288ad437814ff5ea07e8dc95ebb2f6fd1) · [Execution model and costs](docs/indexed-graph.md) · [Rationale](docs/research-decisions.md#why-share-tables-and-use-linked-occurrence-slots)

Blocks 470–500 · [c7a4ae92](https://github.com/david-arruga/atl-lean-formalization/commit/c7a4ae9288ad437814ff5ea07e8dc95ebb2f6fd1). [Indexed graph programs](docs/indexed-graph.md) share the table, build linked adjacency and use a bounded pending stack. For V vertices and E edge occurrences, a directional index takes 3V+11E+2 transitions. Both indices and the counter solve together take at most 9V+24E+6 transitions in the mixed block model, starting with the endpoint banks available. The [combined charge](ATL/Complexity/SharedCosts.lean) is at most qk+74mℓ. It excludes the full cost of producing the endpoint banks and integrating formula and input storage.

**Source comparison.** [AHK02, §5.1 and Theorem 5.2](BIBLIOGRAPHY.md#ahk02) reduce temporal objectives to a game per subformula with linear work in the transition count. [LMO08, §3.1](BIBLIOGRAPHY.md#lmo08) treats explicit concurrent games. Our linked banks, transition bounds and mixed charges are implementation results. The endpoint writer, remaining storage and full cost model keep MC-005 partial. The [binary classification](docs/explicit-completeness.md) is unchanged.

**Verification.** Lean 4.33.1 completed 632 clean jobs, with the same 13 warnings at baseline locations. [AttractorCounters](ATL/Game/AttractorCounters.lean) gained only an appended public consequence of its existing private notification lemma. Its old line 159 warning remains. Kernel replay covered 630 modules including the root. Audit.lean covered 2,992 distinct axiom queries, four type checks, 351 Boolean guards and five message guards. An independent run queried all 98 new theorems. The scan found 19,249 project constants across 629 non-root modules and no project axioms. The direct walk visited 24,747 declarations, finding only propext, Classical.choice and Quot.sound. All five new diagnostics compiled and replayed separately.

**Experiments.** Each diagnostic below gave identical summaries under the interpreter and native code. These are finite checks. The universal results are in the library.

| Diagnostic | Inputs and comparisons | Observations |
|---|---|---|
| [SharedSchedule](checks/SharedSchedule.lean) | Mixed and forced menus, masks, alternating guards, repetitions and a 32-state chain. Compare each bit with RegionEval and SparseEval, start with the semantic checker, and the guarded edge lists with the stopped game. | 40 game and mask pairs, 360 vectors, 1,746 state bits including 676 true. Six additional calls on direct word arrays for one state and 64 forced players. |
| [ForcedTable](checks/ForcedTable.lean) | A typed singleton game with 64 players and a constant successor, testing the empty, full and alternating masks. | All 12 vectors agreed, including strong U with a false guard at the goal and a goal that never holds. |
| [SingletonAccess](checks/SingletonAccess.lean) | Decode a word with a single state and 1, 8, 32 or 64 forced players. Check the singleton shape and call the decoded successor function on the unique all-zero profile directly. | All four X queries accepted. This fixture bypasses enumeration in the general converter. |
| [WordExhaustive](checks/WordExhaustive.lean) | All 256 binary transition tables for two players with two actions each at two states, all masks, guards and targets. Compare X, G and strong U to direct truth conditions. | 49,152 state comparisons, 25,280 true. |
| [IndexStress](checks/IndexStress.lean) | Dirty banks, empty and isolated graphs, loops, parallel edges, a 64-vertex chain and a 64-fold repeated edge. Compare complete row traces and final marks and counts with the reference worklist. | 96 solves on six graphs. For the parallel case the maxima were 65 stack slots and 136 counter blocks. For the chain they were 64 slots and 322 blocks. |

**Diagnostic limit.** The original 64-player fixture went through binary decoding and conversion back to a dense array. The decoder returned and the full-profile list had one element. A separate 15-second interpreter probe stopped before reporting the converted array size. We interrupted the slow exploratory runs and tested direct indexed input and a typed game separately. The separate direct lookup succeeded even with 64 players. The general decoded conversion was not timed to completion. The typed specification and the indexed input model make different assumptions about how successors are supplied.

The earlier sparse vector, exhaustive, validation, predecessor, transfer and successor regressions passed. All 199 cuts were rejected and 44 of 199 single-bit mutations were accepted by validation. RowOverwrite and ProposalOrigin replayed and RootEmission typechecked again.

Follow the [audit instructions](docs/audit-2026-12-13.md#reproduction) for the clean build, audit, dependency walk and replay. Add

```sh
mkdir -p .lake/build/lib/lean/checks
for test in SharedSchedule ForcedTable SingletonAccess WordExhaustive IndexStress; do
  lake env lean -o .lake/build/lib/lean/checks/$test.olean checks/$test.lean
  lake env leanchecker -v checks.$test
  lake env lean --run checks/$test.lean
done
```

For native execution adapt the [C build recipe](docs/staged-predecessor.md#reproducing-the-native-diagnostic) to each source with import root ATL.Complexity.SharedCosts.

## Explicit completeness checkpoint

16 December 2026 · [d9920c7c](https://github.com/david-arruga/atl-lean-formalization/commit/d9920c7c18c2f9d3f90a66d9e9403b1a92e1a3ec) · [Binary classification](docs/explicit-completeness.md) · [Sparse evaluator](docs/sparse-regions.md) · [Research decisions](docs/research-decisions.md#why-save-the-second-operand-in-place)

Blocks 437–469 · [d9920c7c](https://github.com/david-arruga/atl-lean-formalization/commit/d9920c7c18c2f9d3f90a66d9e9403b1a92e1a3ec). [FullDecision.decides](ATL/Complexity/FullDecision.lean) proves first halt in at most 163434(N+2)⁶ ticks on every word. The full machine handles arbitrary nesting and rejects malformed words. The [classification](docs/explicit-completeness.md) uses exactly the acceptance language in the earlier hardness proof. A separate [sparse evaluator](docs/sparse-regions.md) implements source-indexed proposal ranks, a shared result per occurrence and all-state counter solves. The event bound alone does not establish MC-005.

**Source comparison.** [AHK02, §5.1, Proposition 5.1 and Theorem 5.2](BIBLIOGRAPHY.md#ahk02) describe the two-stage move game, PTIME-completeness, fixed-formula hardness and the transition-based upper bound. [LMO08, §3.1, Theorem 3.1](BIBLIOGRAPHY.md#lmo08) specifies explicit structures. We checked the distinction between the two complexity statements and the source of each proposal. Our one-tape upper bound and the log-space writer agree on the full binary language, including malformed-word rejection. MC-006 and MC-008 are proved. The separate sparse implementation has a proof of semantic correctness and selected event counts. MC-005 stays partial.

**Verification.** Lean 4.33.1 completed 601 clean jobs with the same 13 warnings in unchanged sources. Kernel replay covered 599 modules including the root. Audit.lean covered 2,894 distinct axiom queries, four type checks, 351 Boolean guards and five message guards. A standalone check covered all 138 new library theorems. Scanning 18,103 project constants across 598 non-root modules found no project axioms. The direct walk visited 23,562 declarations and found only propext, Classical.choice and Quot.sound. All five new diagnostics compiled and replayed separately.

**Checked counterexample.** [ProposalOrigin](checks/ProposalOrigin.lean) checks both the exact four-edge list and the spurious response caused by collapsing two local proposals from different states. Its two axiom checks are separate from the library audit.

**Experiments.** Each new executable diagnostic produced the same summary in the interpreter and native code. These finite checks complement the universal theorems. Observed maxima are specific to the fixtures.

| Diagnostic | Method | Result |
|---|---|---|
| [FullDecision](checks/FullDecision.lean) | Start from binary words. Compare the machine and semantic checker with a cycle oracle over every starting state, with and without a self-loop. Include false guards, immediate targets, empty and full masks, nonempty stacks generated by surrounding formulas and mixed temporal nesting. | 59 of 96 valid instances accepted. Peak on valid instances was 80,884 ticks. All 49 malformed trials rejected, including the empty word. |
| [FullMatrix](checks/FullMatrix.lean) | Three two-by-three tables. Control depends on player one, player two or both. Test all four masks on G, U and U with a nonempty stack tail. | 15 of 36 accepted. Peak 74,069 ticks. |
| [SparseEval](checks/SparseEval.lean) | Compare every output bit with RegionEval, the start bit with the semantic checker, numeric edges with the dense construction and rank lists with a separate fold over explicitly filtered digits. Include forced menus, simultaneous matching, repetitions and different radices by state. | 38 game and mask pairs, 342 vectors, 1,170 state bits including 478 true. All comparisons and selected event bounds passed. |
| [SparseExhaustive](checks/SparseExhaustive.lean) | All 256 binary successor tables on two states with two players and two actions each, all four masks and all target and guard subsets. Compare X, G and strong U at both states with direct two-state truth conditions. | 49,152 state comparisons, 25,280 true. |

The initial independent oracle for player two used the wrong quantifier order. Table 3, mask 2, target {0} and start 0 exposed the error. Both actions of the second player allow a response to state one. The corrected oracle requires a column with both entries favorable. The library was unchanged. For a singleton goal, a player who cannot force entry from the other state can be kept there indefinitely. This two-state argument does not generalize to larger arenas.

The earlier X decision, validation, predecessor, transfer and successor regressions passed. Validation rejected all 199 truncations and accepted 44 of 199 single-bit mutations. RowOverwrite and RegionSemantics replayed again. RootEmission typechecked again.

Follow the [audit instructions](docs/audit-2026-12-13.md#reproduction) for the clean build, audit, dependency walk and replay. Add

```sh
mkdir -p .lake/build/lib/lean/checks
for test in ProposalOrigin FullDecision FullMatrix SparseEval SparseExhaustive; do
  lake env lean -o .lake/build/lib/lean/checks/$test.olean checks/$test.lean
  lake env leanchecker -v checks.$test
done
for test in FullDecision FullMatrix SparseEval SparseExhaustive; do
  lake env lean --run checks/$test.lean
done
```

For native execution adapt the [C build recipe](docs/staged-predecessor.md#reproducing-the-native-diagnostic) to the four executable sources. Import roots are ATL.Complexity.FullDecision for the two binary tests and ATL.Complexity.SparseWork for both region tests.

## Region decision checkpoint

16 December 2026 · [5bbac408](https://github.com/david-arruga/atl-lean-formalization/commit/5bbac4083d839025275a8b1730becde288210bff) · [Interface and costs](docs/region-decision.md) · [Rationale](docs/research-decisions.md#why-keep-two-generations-of-a-region)

Blocks 414–436 · [5bbac408](https://github.com/david-arruga/atl-lean-formalization/commit/5bbac4083d839025275a8b1730becde288210bff). [Region decision](docs/region-decision.md) preserves the old vector until every row has been queried. The X fragment has a sextic first-halt bound including malformed input. The separate temporal controls charge q physical rounds, return to the operator and erase the temporary layer in at most 100(N+2)⁵ ticks. Strong U still assumes both truth vectors aligned, the target on top and all q marks fresh.

**Source comparison.** [AHK02, Theorem 5.2](BIBLIOGRAPHY.md#ahk02) solves one game per temporal subformula in linear transition time. [LMO08, §3.1, Theorem 3.1](BIBLIOGRAPHY.md#lmo08) covers full ATL on explicit games. Our word-level decision result covers a proper fragment. The q-round iteration uses the existing finite layer proofs and a separate cost model. MC-005, MC-006 and MC-008 remain partial.

**Verification.** Lean 4.33.1 completed 568 clean build jobs with the same 13 warnings in unchanged sources. Kernel replay covered 566 modules including the root. Audit.lean covered 2,756 distinct axiom queries, four type checks, 351 Boolean guards and five message guards. A standalone check covered all 87 new theorems. A scan of 17,315 project constants across 565 non-root modules found no project axioms. The direct walk visited 22,742 declarations and found only propext, Classical.choice and Quot.sound. [RegionSemantics](checks/RegionSemantics.lean) checks three compositions directly against satisfaction, including the time bounds. The two temporal examples assume the child reports, and the until example explicitly supplies alignment. This file and all three executable diagnostics below compiled and replayed separately. The diagnostics are outside the library.

**Experiments.** Each new test produced the same summary in the interpreter and in a native executable. Timeouts are diagnostic limits. The universal time bounds come from the Lean proofs.

| Diagnostic | Inputs and independent checks | Observed result |
|---|---|---|
| [NextDecision](checks/NextDecision.lean) | Raw words for one to three states, singleton, toggling and repeated destinations, Boolean combinations, nested X, empty and full masks. Compare with the semantic checker on the fragment. | 15 of 24 supported instances accepted. Peak on these instances was 76,942 ticks. Six true instances outside the fragment and 13 malformed inputs rejected. |
| [NextMatrix](checks/NextMatrix.lean) | Three two-player tables with menus of size two and three. Forcing the proposition requires the first player, the second player or both. Test all four masks against this arithmetic oracle and the semantic checker. | Five of 12 accepted, peak 41,353 ticks. All 2,047 binary words of length zero through ten rejected by both parser and machine. |
| [FrozenFinish](checks/FrozenFinish.lean) | Local calls on cycles with and without a self-loop, one to three states, empty and full masks, empty and nonempty tails. The oracle uses the shape of the cycle. Check the returned head and a tape interval enclosing the stack and word. | 24 calls passed, peak 16,638 ticks. Strong U starts with aligned inputs. The target state violates the guard, which tests the immediate witness case. |

The earlier restoring-query, validation, predecessor, transfer and successor diagnostics passed. All 199 cuts were rejected and 44 of 199 single-bit mutations were accepted by validation. RowOverwrite replayed separately and RootEmission typechecked again.

Run the standard clean build, audit, dependency walk and replay commands in [the audit instructions](docs/audit-2026-12-13.md#reproduction), then run

```sh
mkdir -p .lake/build/lib/lean/checks
lake env lean -o .lake/build/lib/lean/checks/RegionSemantics.olean checks/RegionSemantics.lean
lake env leanchecker -v checks.RegionSemantics
for test in NextDecision NextMatrix FrozenFinish; do
  lake env lean -o .lake/build/lib/lean/checks/$test.olean checks/$test.lean
  lake env leanchecker -v checks.$test
  lake env lean --run checks/$test.lean
done
```

For native execution adapt the [C build recipe](docs/staged-predecessor.md#reproducing-the-native-diagnostic) to each source above. Use import root ATL.Complexity.NextDecision for the two binary tests and ATL.Complexity.FrozenFinish for temporal calls.

## Restoring query checkpoint

16 December 2026 · [2427986d](https://github.com/david-arruga/atl-lean-formalization/commit/2427986d9bf0b70788ffaa2cb16608f3c0c6e620) · [Interface and costs](docs/restoring-query.md) · [Design rationale](docs/research-decisions.md#why-restore-the-selection)

Blocks 391–413 · [2427986d](https://github.com/david-arruga/atl-lean-formalization/commit/2427986d9bf0b70788ffaa2cb16608f3c0c6e620). The machine starts at an indexed strategic operator i with a selected row, the source report at the stack top and the full stack within the formula capacity. In at most 63(N+2)³ ticks it returns the semantic predecessor bit for the represented set, the same head and the same tape. There is no separate report or mask input. Separate navigation controls install, move and remove the row flag. The [full interface](docs/restoring-query.md) specifies their contracts. The diagnostic sequences the calls externally.

**Source comparison.** [AHK02, Theorem 5.2](BIBLIOGRAPHY.md#ahk02) treats the complete model-checking task and transition-time target. [LMO08, §3.1, Theorem 3.1](BIBLIOGRAPHY.md#lmo08) specifies explicit concurrent games. Our bound charges one local decision on a binary input representation. The descending navigation contracts do not yet constitute a physical loop producing the new truth region. MC-005 and MC-006 remain partial. No catalogue ID changes status.

**Verification.** Lean 4.33.1 completed 545 clean build jobs with the same 13 warnings in unchanged files. The replay matched all 543 ATL modules including the import root. The full audit covered 2,669 distinct axiom queries, four type checks, 351 Boolean guards and five message guards. A separate run covered all 101 new theorems. The scan found 16,603 project constants across 542 non-root modules and no project axioms. The direct walk visited 22,008 declarations, finding only `propext`, `Classical.choice` and `Quot.sound`. The restoring, staged and shift diagnostics compiled and replayed separately.

**Independent checked example.** [RowOverwrite](checks/RowOverwrite.lean) proves two additional diagnostic theorems outside the library. Replacing bits immediately during a descending sweep changes the root answer on a two-state game. The check connects the correct answer to satisfaction of the strategic X formula. This separate diagnostic was compiled, replayed and inspected for axioms independently of Audit.lean.

**Experiments.** [RestoringQuery](checks/RestoringQuery.lean) executed 60 descending traversals with 204 queries in interpreted and native modes. Both runs reported 102 true answers and 102 false answers. The largest observed query took 8,994 live ticks. All reported answers agreed with the evaluator. There were 33 cases of overlapping source and target addresses during report staging. The harness also checked the exact report cost and row navigation costs and compared every cell in the inspected span after each call. It used one to three stack frames with equal and different reports. The front end decodes raw binary words and the harness invokes the component machines on their returned tapes. Arbitrary stack fixtures test the local interface without a claim that the evaluator reaches every such stack.

A separate native stress test used q = 7, 8 and 9, one forced player, reversed state destinations, alternating reports in both phases and no tail frames. All 48 queries had overlapping intervals, 24 returned true, and the maximum was 3,952 ticks. A separate enumeration of coalition action classes reproduced the aggregate answer count of the main fixture. The previous staged, successor, predecessor, transfer, root-emission and validation regressions passed, including rejection of all 199 truncations. Of the 199 single-bit mutations, 44 were canonical.

Use the standard verification commands under the earlier checkpoints and add

```sh
mkdir -p .lake/build/lib/lean/checks
lake env lean -o .lake/build/lib/lean/checks/RestoringQuery.olean checks/RestoringQuery.lean
lake env leanchecker -v checks.RestoringQuery
lake env lean --run checks/RestoringQuery.lean
lake env lean -o .lake/build/lib/lean/checks/RowOverwrite.olean checks/RowOverwrite.lean
lake env leanchecker -v checks.RowOverwrite
```

For native execution use the [previous recipe](docs/staged-predecessor.md#reproducing-the-native-diagnostic) with source `checks/RestoringQuery.lean` and import root `ATL.Complexity.RowTraversal`.

## Staged predecessor checkpoint

16 December 2026 · [a40b67db](https://github.com/david-arruga/atl-lean-formalization/commit/a40b67db9035885f713cbd292a91e3249ac3221f) · [Interface and cost proof](docs/staged-predecessor.md) · [Design rationale](docs/research-decisions.md#why-use-a-restoring-overlay)

Blocks 372–390 · [a40b67db](https://github.com/david-arruga/atl-lean-formalization/commit/a40b67db9035885f713cbd292a91e3249ac3221f). One machine starts at the indexed operator, reads the original word, generates the stream, obtains the mask from the instruction, executes the local query and clears both streams on either answer. It exits at the first table field A within 49(N+2)³ ticks. For a report representing P the returned Boolean agrees with controllable predecessor for P. The persistent stack can be arbitrary. The X specialization uses the same report as the stack top. The workspace still contains a game copy, the report and row boundaries. See the [complete contract](docs/staged-predecessor.md).

**Source comparison.** [AHK02, Theorem 5.2](BIBLIOGRAPHY.md#ahk02) gives the complete model-checking classification and an indexed transition-time bound. [LMO08, §3.1, Theorem 3.1](BIBLIOGRAPHY.md#lmo08) treats explicit concurrent game structures. Our eager candidate and reply scans implement one local semantic predicate on the binary representation. Their cubic upper bound is a repository implementation result. It neither supplies MC-005 nor closes MC-006. No catalogue ID changes status.

**Verification.** Lean 4.33.1 completed 522 clean jobs with the same 13 warnings as the restored baseline. Kernel replay matched exactly the 520 ATL modules including the import root. The full audit covered 2,568 distinct axiom queries, four type checks, 351 Boolean guards and five message guards. Separate queries covered every one of the 82 new theorems. The environment scan found 15,709 project constants in the 519 non-root modules, with no project axiom declarations. The direct dependency traversal visited 21,112 declarations and reported only `propext`, `Classical.choice` and `Quot.sound`. The two diagnostics below were also compiled and replayed separately.

**Experiments.** [StagedPredecessor](checks/StagedPredecessor.lean) ran 672 calls in both interpreted and native modes. The aggregate results agreed. There were 336 true and 336 false answers and an observed maximum of 10,554 ticks. The fixtures included 96 mask overlaps and 96 cases in which reversing the coalition would change the expected answer. The tests cover all three strategic tags, an instruction following negation, one and two stack frames, forced players, repeated destinations and all-false reports. They construct raw words and independent row positions, use the existing indexed layout, and compare the semantic evaluator, head and finite tape span. The two-stack case tests a local query and makes no claim that an arbitrary stack is reachable. These are finite checks. The universal proof covers the complete tape.

The previous predecessor, transfer, successor, root-emission and validation regressions also passed. All 199 cuts were rejected and 44 of 199 single-bit mutations remained valid. To reproduce, run the standard build, audit, dependency and regression commands in the next section and add

```sh
mkdir -p .lake/build/lib/lean/checks
for test in ResponseShift StagedPredecessor; do
  lake env lean -o .lake/build/lib/lean/checks/$test.olean checks/$test.lean
  lake env leanchecker -v checks.$test
done
lake env lean --run checks/StagedPredecessor.lean
```

## Successor stream checkpoint

Blocks 366–371 add the first executed part of frame transport. [ResponseShift](ATL/Complexity/ResponseShift.lean) inserts the reply stop by shifting only the optional output layer. The exact local cost is 2E+3 ticks for either returned Boolean value, including the complete rewind to A. Composed with stream generation, `prepared` costs at most 22(N+2)³ ticks. The data layer is pointwise unchanged, so the adjacent report, encoded word, following row and formula survive even when the terminator is beyond B. The stop, every shifted ordinal and the blank terminator are proved. The [diagnostic](checks/ResponseShift.lean) checks E=1, an all-false stream, both control answers and D=1 with the last reply at B. Repeated successor destinations remain separate profile ordinals by `stream_bit`. The subsequent staged call implements menu and mask transport with an expanded product alphabet. MC-006 remains partial.

**Verification of blocks 366–371 and the reconciled follow-up.** At [6edef299](https://github.com/david-arruga/atl-lean-formalization/commit/6edef299a733add548fd39dfb1b255a49cf8c542), Lean 4.33.1 completed 503 clean build jobs with 13 existing linter warnings in unchanged files. Replay matched all 501 ATL modules including the import root, and `checks.ResponseShift` compiled and replayed separately. `Audit.lean` passed 2,486 distinct axiom queries, including all 29 `ResponseShift` theorems. The direct dependency walk covered 15,014 roots and visited 20,407 declarations; its complete axiom set is `propext`, `Classical.choice` and `Quot.sound`. The added regression proves that a nonblank passive symbol survives in the projected terminator cell. The successor regression exercised 128 streams, 320 hits and 512 physical predecessor queries; its fixture deliberately maps adjacent profiles to repeated destinations. Predecessor, predecessor-transfer, root-emission and both validation modes also passed. All 199 truncations were rejected; 44 of 199 single-bit mutations remained canonical. These are regressions and finite experiments, separate from the proved universal lemmas.

At [cf7c4f7c](https://github.com/david-arruga/atl-lean-formalization/commit/cf7c4f7c848dc32ea4f0f5cc8ee04e573e9908f9), blocks 335–365 prove [physical successor stream generation](docs/successor-stream.md) from an adjacent vector and endpoint markers. The [rationale](docs/research-decisions.md#why-keep-the-successor-stream-contiguous) records the costs of recovering field positions and preserving neighbouring symbols. This is a local contribution toward the explicit-game classification in [AHK02, Theorem 5.2](BIBLIOGRAPHY.md#ahk02) and [LMO08, §3.1](BIBLIOGRAPHY.md#lmo08). This earlier checkpoint preceded physical transport. Full strategic handlers remain open. No catalogue ID changes status.

**Verification.** Lean 4.33.1 completed 502 clean build jobs with 13 existing linter warnings in unchanged files. Replay matched all 500 ATL modules including the import root. Audit.lean passed 2,457 distinct axiom queries, four type checks, 351 Boolean guards and five message guards. The per-declaration scan covered 14,909 constants across 499 modules, including the example imports. The direct dependency walk from those roots visited 20,302 declarations. Both checks found only propext, Classical.choice and Quot.sound. All 118 new theorem queries passed separately. The [successor diagnostic](checks/SuccessorMachine.lean) compiled and replayed separately. Its dependency walk visited 2,693 declarations from 10 roots with the same three axioms. The interpreter and native executable produced identical output. Both earlier predecessor diagnostics replayed and reproduced their output. RootEmission and both ValidationMachine modes passed. All 199 cuts rejected and 44 of 199 bit flips remained canonical.

**Finite experiments.** The harness independently constructs the binary inputs, the initial marker coordinates and the expected streams. Each local read checks its exact duration, result, head and restored neighbourhood. The whole stream check includes the data, both endpoint tags, every output and the erased temporary positions.

| Test | Cases | Observation |
|---|---:|---|
| Isolated reads with automatic fence installation and removal | 432 | Maximum 577 ticks. Both return values, both neighbouring bits and a terminal blank. |
| Streams for complete encoded rows | 128 | 320 hits. Maximum 8,536 ticks. |
| Downstream row queries with experimental transfer | 512 | 253 true, 259 false. All agreed with RegionPass.next. |

The isolated reads use every legal index at state counts 1, 2, 3, 4, 5, 7, 8, 9, 16 and 17. These short synthetic fields test exact lookup time. The polynomial bound with respect to the whole game length uses the additional encoded-game size inequalities. The encoded series uses 1, 2, 3, 4, 5, 8 and 9 states with unequal row sizes, repeated successors and four truth-vector patterns. All four coalitions on two players were tested. The last experiment uses host code to form the query tape from the generated values. It cannot certify the tick cost of that transfer.

A separate native stress run restricted the harness to the final row of games with 16, 17, 31, 32, 33, 64 and 65 states. The successor at ordinal n was q−1−⌊n/2⌋. This puts the truth-vector cursor near its far end. For widths above four the distance marker lies beyond the four-bit formula. All 28 stream runs restored the expected tape, producing 80 hits. The largest observed stream duration was 1,143,328 ticks. All 112 downstream calls matched, 54 positive. This was an additional temporary variant, outside the interpreter comparison.

```sh
lake clean
lake build
lake env lean Audit.lean
lake env leanchecker -v ATL
lake env lean checks/KernelDependencies.lean
mkdir -p .lake/build/lib/lean/checks
lake env lean -o .lake/build/lib/lean/checks/SuccessorMachine.olean checks/SuccessorMachine.lean
lake env leanchecker -v checks.SuccessorMachine
lake env lean --run checks/SuccessorMachine.lean
lake env lean --run checks/PredecessorMachine.lean
lake env lean --run checks/PredecessorTransfer.lean
lake env lean checks/RootEmission.lean
lake env lean --run checks/ValidationMachine.lean
lake env lean --run checks/ValidationMachine.lean --mutate
```

## Predecessor checkpoint

At [98206c0e](https://github.com/david-arruga/atl-lean-formalization/commit/98206c0e9c0fc4a5f76a355f561b2f5950c84521), blocks 298–334 prove [one physical predecessor query](docs/predecessor-machine.md). The [design rationale](docs/research-decisions.md#why-compare-aligned-menus) explains the packed comparison, eager stream access and separation of the two machine interfaces. Our formalization of the full classification in [AHK02, Theorem 5.2](BIBLIOGRAPHY.md#ahk02) and [LMO08, §3.1](BIBLIOGRAPHY.md#lmo08) still needs membership on all words. The indexed upper bound is a separate target. No catalogue ID changes status.

**Verification.** Lean 4.33.1 completed 471 clean build jobs with 13 existing linter warnings in unchanged files. Replay matched all 469 ATL modules including the import root. Audit.lean passed 2,339 distinct axiom queries, four type checks, 351 Boolean guards and five message guards. The per-declaration scan covered 14,179 constants across 468 modules, including the example imports. The direct dependency walk from those roots visited 19,556 declarations. Both checks found only propext, Classical.choice and Quot.sound. All 125 new theorem queries passed separately. The [predecessor diagnostic](checks/PredecessorMachine.lean) compiled and replayed separately. Its dependency walk visited 2,238 declarations from 19 roots and found the same three axioms. The [transfer diagnostic](checks/PredecessorTransfer.lean) replayed separately with 10 roots and 2,533 reachable declarations and the same three axioms. The interpreter and native executable produced identical output on both new diagnostics. The previous IndexedMachine diagnostic replayed and reproduced its previous native output. RootEmission, RowMachine and both ValidationMachine modes passed. All 199 cuts rejected and 44 of 199 bit flips remained canonical.

**Finite experiments.** The harness independently lists action tuples in player order. Each run checks the first answer, head and full visited tape interval, including on false. The comparator and isolated lookup also check exact times.

| Test | Cases | Observation |
|---|---:|---|
| Aligned digit comparisons | 874 | All masks and profile pairs. Non-delimiter mask cells deliberately set. |
| One-row search with cleanup | 660 | 291 positive and 369 negative. Maximum 3,417 ticks. |
| Isolated successor lookup | 288 | Both truth values, short and long prefixes, internal and final fields. Maximum 812 ticks. |

The menu shapes were (1), (1,1,1), (2,2), (2,1,3) and (2,2,2). All masks were tried, including nonadjacent players. Every truth sequence was used through six entries. The eight-entry case used eight patterns. Lookup sizes were 1, 2, 3, 4, 5, 7, 8, 9, 16 and 17 with all valid indices. These maxima describe local samples only.

A second experiment used the actual encoded fields of a three-state game with 6, 1 and 4 entries per row, including repeated destinations. The 88 physical lookups for the eight possible target sets yielded 24 streams. Using these streams with all eight coalitions produced 192 physical queries, 96 positive. Every result agreed with RegionPass.next. The diagnostic itself prepared the field boundaries, collected the bits and laid out the local query frames. It does not measure those transfers or establish composition on a single tape.

```sh
lake clean
lake build
lake env lean Audit.lean
lake env leanchecker -v ATL
lake env lean checks/KernelDependencies.lean
mkdir -p .lake/build/lib/lean/checks
lake env lean -o .lake/build/lib/lean/checks/PredecessorMachine.olean checks/PredecessorMachine.lean
lake env leanchecker -v checks.PredecessorMachine
lake env lean --run checks/PredecessorMachine.lean
lake env lean -o .lake/build/lib/lean/checks/PredecessorTransfer.olean checks/PredecessorTransfer.lean
lake env leanchecker -v checks.PredecessorTransfer
lake env lean --run checks/PredecessorTransfer.lean
lake env lean checks/RootEmission.lean
lake env lean --run checks/RowMachine.lean
lake env lean --run checks/ValidationMachine.lean
lake env lean --run checks/ValidationMachine.lean --mutate
```

## Row index checkpoint

At [3c32ba0d](https://github.com/david-arruga/atl-lean-formalization/commit/3c32ba0d4e8c5fb80f83dd4a74d618bcdecfce31), blocks 268–297 prove [row indexing, total Boolean decision and strategic vector refinement](docs/row-index.md). The [rationale](docs/research-decisions.md#why-index-rows-before-execution) records why the physical alphabet changed and why the two-profile search has a different cost measure. No catalogue ID changes status. The [AHK02](BIBLIOGRAPHY.md#ahk02) indexed bound and the full explicit-game upper bound in [LMO08](BIBLIOGRAPHY.md#lmo08) remain distinct obligations.

**Verification.** Lean 4.33.1 completed 434 clean build jobs with 13 existing linter warnings in unchanged files. Replay matched all 432 ATL modules including the import root. Audit.lean passed 2,214 distinct axiom queries, four type checks, 351 Boolean guards and five message guards. The per-declaration scan covered 13,549 constants across 431 modules, including the example imports. The direct dependency walk from those roots visited 18,852 declarations. Both checks found only propext, Classical.choice and Quot.sound. All 119 new theorem queries passed separately. The [new diagnostic](checks/IndexedMachine.lean) compiled and replayed separately. Its dependency walk visited 4,697 declarations from 12 roots with the same three axioms. The interpreter and native executable produced identical output. The previous AtomMachine diagnostic replayed and reproduced its previous output. RootEmission and both ValidationMachine modes passed. All 199 cuts rejected and 44 of 199 bit flips remained canonical.

**Finite experiments.** The binary fixtures use independent hand-built fields. Only the first three rows below time the physical machine. Maxima describe this sample.

| Experiment | Cases | Result |
|---|---:|---|
| Propositional formulas, 1–5 states, 1, 3 or 5 atoms, all initial states and varying row lengths | 180 | 98 yes and 82 no. Maximum 142,661 ticks. |
| True strategic formulas, including nested occurrences | 5 | All rejected by the fragment decider. |
| Proper prefixes and malformed fields or trailing data | 30 | All rejected. Maximum over these and the five strategic words was 7,075 ticks. |
| Two-counter predecessor against RegionPass.next | 4,096 | 2,000 true and 2,096 false. Every returned outer counter reset. |
| G and strong U vector pairs at depths 0–3 | 1,024 | All matched the old sweeps. |

For the predecessor experiment, the first row has menus 2, 1, 3 and the second 1, 2, 1. The test enumerates all 64 binary successor tables for the first row, all eight coalitions and all four targets. Each sweep has 36 + 4 candidate and reply pairs. The layer comparison uses eight of these tables. The guards and goals are complementary in this diagnostic. A separate temporary test varied guard and goal independently. It checked strong U on two-state games with rows of shapes (2,2) and (1,1), first-row tables ranging over all 16 binary choices and second-row destination 1. All four coalitions, 16 guard and goal combinations and four depths gave 4,096 matching vectors. An independent grouping of joint profiles by their coalition projection also reproduced the aggregate of 2,000 positive predecessor results. These are experiments. The theorems permit arbitrary vectors.

```sh
lake clean
lake build
lake env lean Audit.lean
lake env leanchecker -v ATL
lake env lean checks/KernelDependencies.lean
mkdir -p .lake/build/lib/lean/checks
lake env lean -o .lake/build/lib/lean/checks/IndexedMachine.olean checks/IndexedMachine.lean
lake env leanchecker -v checks.IndexedMachine
lake env lean --run checks/IndexedMachine.lean
lake env lean --run checks/AtomMachine.lean
lake env lean checks/RootEmission.lean
lake env lean --run checks/ValidationMachine.lean
lake env lean --run checks/ValidationMachine.lean --mutate
```

## Selection checkpoint

At [ba7717de](https://github.com/david-arruga/atl-lean-formalization/commit/ba7717de2a5fbd973dc74e895ec396a72fca9a39), blocks 239–267 prove [within-row selection and final readout](docs/atom-selection.md). The selector reuses the binary field as a reversible counter. The [research decisions](docs/research-decisions.md#why-reuse-the-index-as-a-temporary-counter) explain the two different restoration requirements. These are local results for MC-006. The full model-checking classification in [AHK02, Theorem 5.2](BIBLIOGRAPHY.md#ahk02) and [LMO08, Theorem 3.1](BIBLIOGRAPHY.md#lmo08) and the indexed time target still require their respective outstanding proofs.

**Verification.** Lean 4.33.1 completed 404 clean build jobs with 13 existing linter warnings in unchanged files. Replay matched all 402 ATL modules including the import root. Audit.lean passed 2,095 distinct axiom queries, four type checks, 351 Boolean guards and five message guards. The per-declaration scan covered 12,857 constants across the 401 modules below the root, including the example imports. The direct dependency walk from the same roots visited 18,133 declarations. The only reachable axioms were propext, Classical.choice and Quot.sound. All 112 new theorem queries also passed separately. The [atom diagnostic](checks/AtomMachine.lean) compiled and replayed independently. A dependency walk from its 17 declarations visited 4,544 declarations and found only the same three axioms. The interpreter and native executable agreed on the results. The previous reverse execution diagnostic replayed and reproduced its output exactly. RootEmission and both ValidationMachine modes passed. All 199 cuts rejected and 44 of 199 bit flips remained canonical.

**Finite experiments.** The field tests used counts 1, 2, 3, 4, 5, 8, 9, 16 and 17. All positions were exercised for each count, including the largest legal index for non-powers of two. The three rows had one, three and two available actions. The harness independently constructed the indexed tape and the expected stack.

| Experiment | Trials | Observations |
|---|---:|---|
| First-state sample from the tag | 130 | Both an internal and a final atom. Maximum 3,379 ticks. |
| Lookup only | 195 | Exact register cost, tape and selected position checked. |
| Lookup and copy | 195 | Three calls per field, at most 5,880 ticks in total excluding inter-row navigation. |
| Final readout | 130 | Each initial position with both possible truth values. Maximum 1,771 ticks. |
| End-to-end singleton games | 60 | 36 true and 24 false. Maximum 21,593 ticks. |

The last test starts at cell zero with the ordinary binary word. It runs validation, indexing, the reverse driver, Boolean and singleton atom handlers and readout. It uses only one state and three query shapes, an atom, a negated atom and a disjunction with a negated left operand. Strategic branches are unused. The trial count includes repeated inputs when the first and last atoms coincide. The multi-row copy test still supplies the starts of the rows. No experiment replaces the missing general navigation proof.

**Additional native stress test.** A separate run reused fixture p (p−1) and readout p (p−1) with a vector of p−1 false bits followed by true. For p equal to 32, 33, 64 and 65 the readouts took 4,681, 5,073, 15,675 and 16,393 ticks. The first-state routines for the two tag positions at p = 65 took at most 28,435 ticks. These runs exercise changes in width and a borrow across six zeros. They are outside the default diagnostic counts.

After a clean build and the [standard audit](docs/audit-2026-12-13.md#reproduction), run

```sh
mkdir -p .lake/build/lib/lean/checks
lake env lean -o .lake/build/lib/lean/checks/AtomMachine.olean checks/AtomMachine.lean
lake env leanchecker -v checks.AtomMachine
lake env lean --run checks/AtomMachine.lean
lake env lean --run checks/ReverseMachine.lean
lake env lean checks/KernelDependencies.lean
lake env lean checks/RootEmission.lean
lake env lean --run checks/ValidationMachine.lean
lake env lean --run checks/ValidationMachine.lean --mutate
```

## Reverse execution checkpoint

At [e7789775](https://github.com/david-arruga/atl-lean-formalization/commit/e77897754b94a28763b7f84e9b06c483f2c7a13b), blocks 210–238 implement [reverse navigation and Boolean stack operations](docs/reverse-execution.md). The physical driver charges every transfer between bodies. The uniform polynomial criterion still assumes four cases and readout. The atom schedule counts the copies at specified label addresses. These local implementation results leave the full targets in [AHK02, Theorem 5.2](BIBLIOGRAPHY.md#ahk02) and [LMO08, Theorem 3.1](BIBLIOGRAPHY.md#lmo08) open in the same respects as before. See the [stack design rationale](docs/research-decisions.md#why-place-the-stack-beyond-a-blank).

**Verification.** Lean 4.33.1 completed 376 clean build jobs with 13 existing linter warnings in unchanged files. Replay matched all 374 ATL modules including the import root. Audit.lean passed 1,983 distinct axiom queries, four type checks, 351 Boolean guards and five message guards. The per-declaration scan covered 12,299 constants across the 373 modules below the root, including the example imports. The direct dependency walk from the same roots visited 17,461 declarations. The only reachable axioms were propext, Classical.choice and Quot.sound. All 105 new theorem queries also passed separately. The [new diagnostic](checks/ReverseMachine.lean) compiled and replayed independently. A separate dependency walk from its 19 declarations visited 4,492 declarations and found only the same three axioms. The interpreter and native executable produced identical output. RootEmission and the default ValidationMachine regression passed.

**Finite experiments.** The empty-body traversal matched the proved time on all four fixtures below. Each predecessor call was also run individually, including the final miss. A separate driver test used six immediate-return handlers and checked the six extra ticks per dispatch. Five malformed fixtures rejected.

| Input bits | Nodes | Preparation | Read-only loop | Total ticks |
|---:|---:|---:|---:|---:|
| 15 | 1 | 3,023 | 23 | 3,046 |
| 25 | 4 | 6,204 | 42 | 6,246 |
| 30 | 5 | 7,574 | 50 | 7,624 |
| 38 | 2 | 18,643 | 49 | 18,692 |

The Boolean test used synthetic stacks with a lower sentinel. It exhausted the 126 vectors of widths one through six and the 340 ordered pairs of equal widths one through four. It checked the returned cursor, tick count and tape interval. Separate label-copy fixtures covered 1, 2, 3, 4, 5, 8, 9, 16 and 17 states. The last used 3,624 ticks for the separator and copies only. A three-state game with one, three and two actions had rows of 7, 13 and 10 bits. All nine label locations agreed with literal offsets and produced the expected copies.

For ¬a ∨ b the harness chained the actual output tapes of individual calls. It supplied row positions, moved between calls and inspected the final vector externally. All 21 start states across games of sizes one through six matched the expected region and reference answer, with eleven true and ten false. This experiment supplies no end-to-end machine-time bound.

After a clean build and the [standard audit](docs/audit-2026-12-13.md#reproduction), run

```sh
mkdir -p .lake/build/lib/lean/checks
lake env lean -o .lake/build/lib/lean/checks/ReverseMachine.olean checks/ReverseMachine.lean
lake env leanchecker -v checks.ReverseMachine
lake env lean --run checks/ReverseMachine.lean
lake env lean checks/KernelDependencies.lean
lake env lean checks/RootEmission.lean
lake env lean --run checks/ValidationMachine.lean
```

## Validation checkpoint

At [0826c3ff](https://github.com/david-arruga/atl-lean-formalization/commit/0826c3ff65b7906b1099a21747433fdf7cce4f9b), blocks 178–209 prove [whole-word validation and indexing](docs/validation-machine.md). One uniform machine decides the image of the encoding in polynomial time. A second prepares the instruction tape. The equivalence for MC-006 leaves a polynomial-time semantic machine on the canonical image. These are implementation results toward [AHK02, Theorem 5.2](BIBLIOGRAPHY.md#ahk02) and [LMO08, Theorem 3.1](BIBLIOGRAPHY.md#lmo08). The independent indexed bound and the classification of the full language retain their previous status. See [design choices](docs/research-decisions.md#why-return-to-zero-before-marking-instructions).

**Verification.** Lean 4.33.1 completed 348 clean build jobs with 13 existing linter warnings in unchanged files. Replay matched all 346 ATL modules including the import root. Audit.lean passed 1,878 distinct axiom queries, four type checks, 351 Boolean guards and five message guards. The per-declaration scan covered 11,737 constants across the 345 modules below the root. The direct dependency walk from the same roots visited 16,739 declarations. The only reachable axioms were propext, Classical.choice and Quot.sound. The 115 new queries and eleven new Boolean guards also ran separately. The three supplied-countdown proofs now live in [RowBank](ATL/Complexity/RowBank.lean). Both the compatibility wrapper and the validation diagnostic compiled and replayed separately. The root emission regression passed.

**Finite experiments.** The validator rejected every one of the 2,047 binary words of length zero through ten. Both machines rejected twelve further fixtures, including an incomplete row, an invalid successor, reserved tags, missing children, an unused atom code and trailing data. On seven valid fixtures the interpreter and native executable agreed on the following observations. The last column comes from the reference evaluator. Both machines accepted every row of this table.

| Bits | Case | Validation ticks | Preparation ticks including validation | Starts descending | Reference truth |
|---:|---|---:|---:|---|---|
| 15 | Atom | 1,522 | 3,023 | 11 | true |
| 18 | Negation | 1,781 | 3,539 | 14, 11 | false |
| 22 | Disjunction | 2,739 | 5,452 | 18, 14, 11 | true |
| 30 | Nested G and U | 3,803 | 7,574 | 26, 23, 19, 15, 11 | false |
| 38 | X with mask 10 | 9,343 | 18,643 | 34, 29 | true |
| 38 | X with mask 01 | 9,343 | 18,643 | 34, 29 | false |
| 38 | Three states and three atoms | 8,728 | 17,412 | 33 | true |

**Mutation diagnostic.** For each of these seven words, take every proper prefix and separately complement each bit in place. Count trials with multiplicity. Both machines, GameScan.valid and the success flag of decodeGame agreed on all 398 trials. All 199 cuts rejected. Of 199 single-bit flips, 44 still gave canonical inputs. The largest observed preparation time in this test was 18,643 ticks. This test checks the final preparation cursor on accepted mutations. The full mark comparison uses the seven original fixtures above.

After the [standard checks](ESTADO.md#handoff-procedure), reproduce the diagnostic with the following commands.

```sh
mkdir -p .lake/build/lib/lean/checks
lake env lean -o .lake/build/lib/lean/checks/ValidationMachine.olean checks/ValidationMachine.lean
lake env leanchecker -v checks.ValidationMachine
lake env lean --run checks/ValidationMachine.lean
lake env lean --run checks/ValidationMachine.lean --mutate
lake env lean -o .lake/build/lib/lean/checks/RowCountdown.olean checks/RowCountdown.lean
lake env leanchecker -v checks.RowCountdown
lake env lean checks/KernelDependencies.lean
```

## Complete row checkpoint

At [233df4bb](https://github.com/david-arruga/atl-lean-formalization/commit/233df4bbbbd30eb482550477902e686a84486e38), blocks 139–177 prove [two first-halt results](docs/row-machine.md). The general machine reaches the end of row zero in polynomial time or rejects. The one-bit machine reaches the query for one or two states. A positive prefix answer allows an empty or malformed query. These are implementation results toward MC-006. The full targets in [AHK02, Theorem 5.2](BIBLIOGRAPHY.md#ahk02) and [LMO08, Theorem 3.1](BIBLIOGRAPHY.md#lmo08) retain their previous status. The [research decisions](docs/research-decisions.md#why-simulate-a-gap) explain why the comparison was reused with a larger work alphabet.

**Verification.** Lean 4.33.1 completed 316 clean build jobs with 13 existing linter warnings in unchanged files. Replay matched all 314 ATL modules including the import root. Audit.lean passed 1,763 distinct axiom queries, four type checks, 340 Boolean guards and five message guards. The per-declaration scan covered 11,220 constants across the 313 modules below the root. The direct dependency walk from the same roots visited 16,145 declarations. The only reachable axioms were propext, Classical.choice and Quot.sound. The 146 new axiom queries and eight new guards also ran separately. The [row diagnostic](checks/RowMachine.lean) was compiled and replayed separately. Native execution and the Lean interpreter agreed on all reported counts. The earlier prefix and directory tests reproduced the prior output exactly, and the promised row-cursor check replayed. The [countdown diagnostic](checks/RowCountdown.lean) passed three separate axiom queries and kernel replay. A direct walk from its 16 declaration roots visited 3,436 declarations and found only the same three axioms. The diagnostic requires an existing counter and is outside the ATL import root.

**Finite experiments.** Both machines agreed with their respective parsers on all 8,191 words of length zero through twelve. The general row machine accepted 14 and the one-bit machine accepted six. Another 123 independently constructed general-row cases exercised one to five bits per state index, zero-ending valuations, singleton menus, multiple carries, short fields and unused numeric codes. The longest observed success among those fixtures took 12,241 ticks. Successful runs checked the exact head, unread bits and every tape cell in the visited interval.

For the [38-bit example](docs/binary-games.md#a-38-bit-example) at each possible start state, the general machine stopped at offset 23 in 2,724 ticks. The one-bit machine reached offset 29 in 994 ticks. The reference query was true in both runs. These are different finite controls and stopping conditions. The observations establish no comparison of asymptotic complexity. The diagnostic also distinguishes a missing second row from a complete two-row prefix with no query.

A 273-bit word with 65 binary menus and three states advertised $2^{65}$ successors. The available three bits encoded a valid two-bit successor followed by half of the next field. The unrestricted machine rejected after 31,059 ticks from the initial configuration, including preparation. Unlike the earlier guarded stress test, this measurement includes all work from cell zero. It is an experiment on one input, independent of the general time proof.

```sh
mkdir -p .lake/build/lib/lean/checks
lake env lean -o .lake/build/lib/lean/checks/RowMachine.olean checks/RowMachine.lean
lake env leanchecker -v checks.RowMachine
lake env lean --run checks/RowMachine.lean
lake env lean -o .lake/build/lib/lean/checks/RowCountdown.olean checks/RowCountdown.lean
lake env leanchecker -v checks.RowCountdown
lake env lean --run checks/DirectoryMachine.lean
lake env lean --run checks/PrefixMachine.lean
lake env lean checks/KernelDependencies.lean
```

## Directory checkpoint

At [883f8d48](https://github.com/david-arruga/atl-lean-formalization/commit/883f8d488c54725acc1ed6f4bfa8d1ccb199d320), blocks 114–138 advance MC-006 to the first successor table on the original input. The [directory theorem](docs/decision-prefix.md#through-the-first-menu-directory) bounds the first halt, including malformed words. The [streaming traversal](docs/decision-prefix.md#successor-tables-with-prepared-boundaries) agrees with the reference reader on every payload. Its machine version assumes two boundary cells and a field routine. The concrete instance for one or two states restores its prepared tape on success. These are local implementation results. [AHK02, Theorem 5.2](BIBLIOGRAPHY.md#ahk02) and [LMO08, Theorem 3.1](BIBLIOGRAPHY.md#lmo08) concern the full model-checking problem. No catalogue status changes.

**Verification.** Lean 4.33.1 completed 278 clean build jobs with 13 existing linter warnings in unchanged files. Replay matched all 276 ATL modules including the import root. Audit.lean passed 1,617 distinct axiom queries, four type checks, 332 Boolean guards and five message guards. The per-declaration scan covered 10,591 constants across the 275 modules below the root. The direct dependency walk from the same roots visited 15,506 declarations. The only reachable axioms were propext, Classical.choice and Quot.sound. The 102 new axiom queries and 12 new Boolean guards also ran separately. The independent diagnostic below was compiled, replayed and executed separately. The [decision record](docs/research-decisions.md#why-stream-a-potentially-enormous-table) explains the choice of a streaming counter.

**Finite experiments.** [DirectoryMachine](checks/DirectoryMachine.lean) compares first answers against the parser for all 8,191 words of length zero through twelve. Exactly 42 passed. Another 1,302 directory fixtures used explicit field widths, payloads, truncations and zero counts. The longest successful run in that set took 1,049 ticks. Successful runs checked the head and all cells in the visited interval. The 488 prepared table runs used independently computed products and one-bit range tests, including the empty menu list for the internal base case. The largest observed time there was 335 ticks.

A separate stress test used 65 menus of size two. With no payload the directory alone accepted after 22,944 ticks. On a separately prepared tape with three payload bits, the two-state table machine rejected after 50 ticks. The advertised product was $2^{65}$. These are two different starting configurations. Their times cannot be added to give an end-to-end bound.

```sh
mkdir -p .lake/build/lib/lean/checks
lake env lean -o .lake/build/lib/lean/checks/DirectoryMachine.olean checks/DirectoryMachine.lean
lake env leanchecker -v checks.DirectoryMachine
lake env lean --run checks/DirectoryMachine.lean
lake env lean checks/KernelDependencies.lean
```

## Decision prefix checkpoint

At [7d1f32cf](https://github.com/david-arruga/atl-lean-formalization/commit/7d1f32cfc6c63ad2a264cae982781f60488057c8), blocks 90–113 prove a quadratic first-halt bound on the actual decision machine through the start index. [The proof](docs/decision-prefix.md) checks the three positive unary headers, verifies the full binary field and its numeric range, and restores the tape on success. The [decision record](docs/research-decisions.md) explains why the project keeps separate proofs for polynomial membership and the fine upper bound. [AHK02, Theorem 5.2](BIBLIOGRAPHY.md#ahk02) and [LMO08, Theorem 3.1](BIBLIOGRAPHY.md#lmo08) concern the complete model-checking problem. The prefix language, marks and tick budget are local implementation results. No catalogue status changes.

**Verification.** Lean 4.33.1 completed 253 clean build jobs with 13 existing linter warnings in unchanged files. Replay matched all 251 ATL modules including the import root. Audit.lean passed 1,515 distinct axiom queries, four type checks and 320 guards. The per-declaration scan covered 10,212 constants across the 250 modules below the root. The direct dependency walk from the same roots visited 15,117 declarations. The only reachable axioms were propext, Classical.choice and Quot.sound. The 132 new queries and 21 new guards also ran separately. [RowCursor.promised](checks/RowCursor.lean) was compiled and replayed separately and depends only on the same three axioms. On a valid game querying atom zero at state zero, one further tick suffices to read the correct answer. The diagnostic does not check the promise.

**Finite experiments.** [PrefixMachine](checks/PrefixMachine.lean) runs the actual tick function to its first answer. All 4,095 words of lengths zero through eleven agreed with the prefix parser. Of these, 202 passed. An independent width table for q from 1 through 17 supplied 306 valid and 102 out-of-range complete cases, with and without trailing bits, plus 187 truncated cases. All matched. Complete fields also restored every cell in the visited interval, even on numeric rejection. The longest observed complete-field run for q through 17 took 786 ticks. Another 22 cases bracketed 32 and 64 states, covering complete and short inputs. The largest observed run in this second set took 3,435 ticks for q = 65. These experiments do not establish the universal bound.

```sh
lake env lean --run checks/PrefixMachine.lean
lake env lean checks/KernelDependencies.lean
mkdir -p .lake/build/lib/lean/checks
lake env lean -o .lake/build/lib/lean/checks/RowCursor.olean checks/RowCursor.lean
lake env leanchecker -v checks.RowCursor
```

## Word evaluation checkpoint

At [a8492b92](https://github.com/david-arruga/atl-lean-formalization/commit/a8492b92c0faacd75c8522db359d1cc55e31b29d), blocks 67–89 give [a validated explicit evaluator](docs/word-evaluation.md) and polynomial event counts. The goal in [AHK02, Theorem 5.2](BIBLIOGRAPHY.md#ahk02) and [LMO08, Theorem 3.1](BIBLIOGRAPHY.md#lmo08) concerns time. The word-level construction here leaves the decision-machine simulation open. No catalogue status changes.

**Verification.** Lean 4.33.1 completed 230 clean build jobs with 13 existing linter warnings in unchanged files. Kernel replay matched all 228 ATL modules including the import root. Audit.lean passed 1,383 distinct axiom queries, four type checks and 299 guards. The per-declaration scan covered 9,690 constants in the 227 modules below the root. A second walk from those roots visited 14,554 checked declarations without consulting imported axiom summaries. The only reachable axioms were propext, Classical.choice and Quot.sound. The 133 added queries and 19 new guards also ran separately. The [direct walk](checks/KernelDependencies.lean) follows types, available bodies, inductive declarations, constructors and recursor rules. It checks the union of assumptions and complements the named queries. The [quadratic family](checks/SweepSeparation.lean) was compiled and replayed separately. Its two final declarations also report only the three standard axioms.

**Finite experiments.** [WordCost](checks/WordCost.lean) compares against the original decoder and decision on all 65,535 binary words of lengths zero through fifteen. Exactly two decode. A second enumeration uses two states, two players, two actions each, one atom, 256 transition functions, four labelings, both starts, all four coalitions and four objectives. Direct two-state conditions agree with all 32,768 results, including 17,088 true answers. The largest observed transition count per evaluation was 16 probes.

[WordMutations](checks/WordMutations.lean) checks a 118-bit nested formula instance on three states with varying menu sizes. The independently calculated boundaries and successors match all 19 fields. Replacing any one successor with the unused code 3 causes rejection. All 118 strict prefixes and both one-bit extensions fail. Of 118 one-bit flips, 49 remain valid. Full reports agree with the reference on these mutations. The experiments are diagnostics, separate from the universal proofs.

```sh
lake env lean checks/KernelDependencies.lean
lake env lean --run checks/WordCost.lean
lake env lean --run checks/WordMutations.lean
mkdir -p .lake/build/lib/lean/checks
lake env lean -o .lake/build/lib/lean/checks/SweepSeparation.olean checks/SweepSeparation.lean
lake env leanchecker -v checks.SweepSeparation
```

## Fixed-query hardness checkpoint

At [05523c2d](https://github.com/david-arruga/atl-lean-formalization/commit/05523c2d7594f9ea8e048b348ae80030d5fab304), blocks 57–66 complete [MC-007](THEOREM_CATALOGUE.md#model-checking). [Theorem 5.2 of AHK02](BIBLIOGRAPHY.md#ahk02) gives the target restriction. The [Lean construction](docs/transducers.md#complete-reduction) starts from each polynomial-time decider, with no imported hard problem. The explicit many-one map is total and has a first halt with the exact output within logarithmic work space. MC-005, MC-006, MC-008 and the alternate proofs MC-012 and MC-013 retain their earlier status.

**Verification.** Lean 4.33.1 completed 207 clean build jobs with 13 existing linter warnings in unchanged files. Kernel replay matched all 205 modules including the import root. Audit.lean passed 1,250 distinct axiom queries, four type checks and 280 guards. A separate environment scan inspected 8,769 constants across the 204 modules below the root. No project axioms or dependencies outside propext, Classical.choice and Quot.sound were found. The 85 added queries were also checked separately. Comparing the five modified implementation modules with block 56 found no changed public theorem statements. [FixedRange](checks/FixedRange.lean) checks that the same map supplies polynomial length, the restricted signature and both equivalences, including on rejected inputs.

**Experiments.** [ClaimWords](checks/ClaimWords.lean) builds the headers and table by integer arithmetic and reuses the query payload. For a stationary one-control machine with each final answer, it compares the encoder and the three writer blocks on the empty word and both one-bit words. Each of the six words has 320,527 bits. [ChallengeRows](checks/ChallengeRows.lean) compares all 17,280 challenge rows at horizons 1, 2 and 3 with independent mixed-radix and circular index calculations. Horizon 2 tests the table construction outside the actual deadline sequence. These comparisons do not run the full transducer. The earlier full-root simulation remains inconclusive. Additional tick-level trials of the circular shifts were stopped before completion and supply no experimental evidence. The shift proofs and the arithmetic boundary guards passed.

```sh
lake env lean checks/FixedRange.lean
lake env lean --run checks/ClaimWords.lean
lake env lean --run checks/ChallengeRows.lean
```

## First claim checkpoint

At [30172f88](https://github.com/david-arruga/atl-lean-formalization/commit/30172f88fec6d58f649d84612b0895e03a912fdf), [FirstClaim](docs/transducers.md#first-claim) identifies the first proposal and proves a uniform prefix through ID 3. The general time-zero identity covers both sinks. The specialized writer does not need an input test because the control component already disagrees. This is a local implementation result towards MC-007. The fixed-query lower bound in [AHK02 Thm. 5.2](BIBLIOGRAPHY.md#ahk02) does not specify these fields.

**Verification.** Lean 4.33.1 completed 195 clean build jobs with 13 existing linter warnings. Kernel replay matched all 193 modules including the import root. Audit.lean passed 1,165 distinct axiom queries and four type checks. The environment scan covered 8,505 constants from 192 modules below the root. No project axioms or dependencies outside propext, Classical.choice and Quot.sound were found. A standalone import checked the ten new theorems and ten guards.

**Experiment.** For one control and no extra symbols, the empty word and both one-bit words were checked at horizon one. An independent integer calculation enumerated IDs 3 through 50, with six proposals at each of eight addresses. At address zero the expected cell codes were 1, 3 and 5 for empty, false and true respectively. At other addresses the code was zero. All 144 encoded rows agreed bit for bit, including 24 Win rows and 120 Lose rows. Each retained 216 successors. This compares the encoding with explicit bit lists. The full transducer execution is covered by the proof.

## Absorbing rows checkpoint

At [a775c18d](https://github.com/david-arruga/atl-lean-formalization/commit/a775c18d14d620cc52875a5afcbee03fba9fa80e), [SinkRows](docs/transducers.md#absorbing-rows) proves a uniform prefix through Win and Lose with an explicit remaining word. This is an implementation lemma for MC-007. The self-loops and their numbering follow from the repository's ClaimGame and ClaimIndex definitions. [AHK02 Thm. 5.2](BIBLIOGRAPHY.md#ahk02) supplies the fixed-query hardness target. The remaining table still prevents an application of hard_of_writer.

**Verification.** Lean 4.33.1 completed 194 clean build jobs with 13 existing linter warnings. Kernel replay matched all 192 modules including the import root. Audit.lean passed 1,155 distinct axiom queries and four type checks. The environment scan covered 8,470 constants from 191 modules below the root. No project axioms or dependencies outside propext, Classical.choice and Quot.sound were found. A standalone import checked the nine new theorems and seven guards.

**Experiment.** The guards check two horizon-zero rows and the 2,168-bit cut, then exercise the fixed header, the addition from a prepared marker, scanning and return. A separate sweep varied index width from 2 through 20, padding over 0, 1 and 5, exponent over 0, 1 and 2, and both flags. All 342 cases passed. The simulator supplied the high bit, checked every head position and inspected the bank plus a sentinel. This tests the final stages only. The proof from blank tape also covers marker preparation.

## Root row emission checkpoint

At [a5425ccf](https://github.com/david-arruga/atl-lean-formalization/commit/a5425ccfe0f92ef3d294072aa26e3ae0dcd8fefc), [the complete root row](docs/transducers.md#complete-root-row) is a uniform log-space prefix of the canonical game. The control-zero hypothesis belongs only to the specialization for Lose. The full row permits every answer pattern. Five slots suffice for a fixed move. The uniform loop uses a sixth slot and preserves the peak after allocation. MC-007 remains partial.

**Literature.** [AHK02 Thm. 5.2](BIBLIOGRAPHY.md#ahk02) invokes AND–OR reachability for the fixed-query lower bound. [I81 §5 Prop. 6](BIBLIOGRAPHY.md#i81) gives the AGAP result and sketches hardness. Neither reference proves this project's binary writer. The implementation uses the direct local computation route.

**Verification.** Lean 4.33.1 completed 193 clean build jobs with 13 existing linter warnings. Kernel replay matched all 191 modules including the import root. Audit.lean passed 1,146 distinct axiom queries and four type checks. The environment scan covered 8,447 constants from 190 modules below the root, with no project axioms or dependencies outside propext, Classical.choice and Quot.sound. A standalone import checked all 62 additional theorems and 14 guards. The guards include a start control different from zero, all three answer cases, the first and last group boundaries and the carry into bit one at minimum and padded widths.

**Experiments.** A separate Lean enumeration compared the root groups and the earlier ordered bit list with an integer calculation of each destination. It covered one to four controls, zero to two extra work symbols, all ternary answer vectors and horizons 0, 1, 2, 3, 7 and 8. All 2,160 cases and 552,096 fields agreed. Horizon zero tests indexing only. The actual deadline is at least one.

<details>
<summary>Reproduce the numeric comparison with Lean 4.33.1</summary>

Save this block outside the source tree and use `lake env lean` on it after building the project.

```lean
import ATL.Complexity.RootComplete
open ATL.Complexity ClaimGame
def sweep (n a h mask : Nat) : IO Nat := do
  let D : Machine (n+1) a := {
    start := Fin.last n
    answer := fun q => match mask / (3^q.val) % 3 with
      | 0 => none
      | 1 => some false
      | _ => some true
    transition := fun q b => ⟨q,b,.stay⟩ }
  let C := (3+a)*(n+2)
  let W := 4*(h+1)
  let Q := 3+(h+1)*W*C+h*W*C^3
  let mut d := 1
  while 2^d < Q do d := d+1
  let mut expect := #[]
  for j in [:W] do
    for s in [:3+a] do
      for q in [:n+1] do
        let yes := mask / (3^q) % 3 == 2
        let v := if yes then 3+(h*W+j)*C+s*(n+2)+1+q else 2
        unless v < Q do throw (IO.userError "range")
        for bit in [:d] do expect := expect.push (v.testBit (d-1-bit))
  let actual := (List.finRange (Circular.width h)).flatMap (LiveTarget.groupBits (H:=h) D)
  unless actual == expect.toList && actual == RootSuccessors.bits D h do
    throw (IO.userError s!"mismatch {n+1} {a} {h} {mask}")
  return W*(3+a)*(n+1)
def main : IO Unit := do
  let mut fields := 0
  let mut cases := 0
  for n in [:4] do
    for a in [:3] do
      for h in [0,1,2,3,7,8] do
        for mask in [:3^(n+1)] do
          fields := fields + (← sweep n a h mask)
          cases := cases + 1
  IO.println s!"{cases} cases {fields} fields"
#eval main
```

</details>

A native simulator cached deterministic commands by control, input position and work symbol. For the first successor it checked the whole emitted prefix against explicit indices, both heads and the complete tape against the snapshot after the first five bits. Each run used one control and no extra symbols. The two non-accepting answers gave equal tick counts. These observations concern sample executions. The uniform bounds come from the Lean proofs above.

| Input | Exponent | Coefficient | States | Ticks for none or false | Ticks for true | Peak cells |
|---|---:|---:|---:|---:|---:|---:|
| Empty | 0 | 12 | 1,827 | 6,750,937 | 6,823,974 | 72 |
| One true bit | 1 | 8 | 10,755 | 34,841,552 | 35,145,267 | 93 |
| Empty | 2 | 17 | 49,923 | 134,651,667 | 135,816,802 | 97 |

A separate component simulation used three controls, no extra symbols, the empty input, exponent zero and 16-bit registers. With $H=1$, $C=12$ and $Q=14019$, it supplied $2^{14}+96$ for the accepting case and $2^{14}$ for the two other cases. It checked the arithmetic finish and scanner on each of the 72 fields. The expected accepting target was $100+12j+4s$ for control zero. Both other controls had target 2. All eight address steps matched, with the stop flag only on reaching 8. Clearing restored zero. The 833,168 ticks include the final clear and exclude preparation, allocation and linking. Each component checked its head bound and the entire test tape including a sentinel.

<details>
<summary>Reproduce the component experiment</summary>

Save the following as `Parts.lean` in the project root and use the native commands below with `Parts` in place of `RootEmission` and the input path `Parts.lean`.

```lean
import Std
import ATL.Complexity.RootComplete
open ATL.Complexity Adjacent BinaryCounter RegisterAccess
def runPart (R : Routine) (t expected : Tape) (bits : List Bool) (exit : Option Bool)
    (home stop : Nat) : IO Nat := do
  let m := R.runOn
  let mut ctrl := m.start
  let mut head := home
  let mut tape := ((List.range (stop+1)).map t).toArray
  let mut out := #[]
  let mut ticks := 0
  let mut cache : Std.HashMap Nat (Command R.n 1) := {}
  for _ in [:10000000] do
    let some s := tape[head]? | throw (IO.userError "outside")
    let code := match s with
    | .blank => 0
    | .input false => 1
    | .input true => 2
    | .work _ => 3
    let key := ctrl.val * 4 + code
    let mut cmd := cache[key]?
    if cmd.isNone then
      if m.halt ctrl then break
      let fresh := m.transition ctrl .left s
      cache := cache.insert key fresh
      cmd := some fresh
    let some d := cmd | throw (IO.userError "missing")
    unless Transducer.shift (w := []) 0 d.inputMove == 0 do throw (IO.userError "cursor")
    tape := tape.set! head d.write
    head := Transducer.move head d.workMove
    if head > home then throw (IO.userError "head")
    ctrl := d.target
    if let some bit := d.emit then out := out.push bit
    ticks := ticks+1
  unless m.halt ctrl && (exit.all fun f => ctrl == R.exit f) && head == home &&
      tape.toList == (List.range (stop+1)).map expected && out.toList == bits do
    throw (IO.userError s!"fail after {ticks}")
  return ticks

def main : IO Unit := do
  let c := 16
  let home := offset c 5 []
  let stop := offset c 6 []
  let set := fun j (x : Nat) t => layout (offset c j []) ((List.range c).map x.testBit) t
  let base := set 0 1 (put (bank c [] 6) stop (.input true))
  let mut ticks := 0
  let mut count := 0
  for j in [:8] do
    let t := set 4 j base
    for s in List.finRange (3+0) do
      for q in List.finRange 3 do
        let yes := q.val == 0
        let x := if yes then 100+12*j+4*s.val else 2
        let high := 16384 + if yes then 96 else 0
        let slot := set 3 (16384+x) t
        ticks := ticks + (← runPart (LiveTarget.finish (a:=0) 0 s q yes) (set 3 high t)
          slot [] none home stop)
        ticks := ticks + (← runPart LiveTarget.scanner.farther slot t
          ((List.range 14).reverse.map x.testBit) (some true) home stop)
        count := count+1
    ticks := ticks + (← runPart (RootLoop.next 0) t (set 4 (j+1) base) []
      (some (j+1 == 8)) home stop)
    IO.println s!"{count} fields, {j+1} address steps, {ticks} ticks"
  let reset := ← runPart RootLoop.clear (set 4 8 base) base [] (some true) home stop
  IO.println s!"clear {reset}, total {ticks+reset}"

```

</details>

**Experimental limit.** The full-row executable compiled. The monolithic simulation was interrupted after about 37 minutes without a result for the full row. No full-row tick count, observed peak or simulation success is claimed. The first-field measurements above came from a separate run. The kernel-checked row theorem and the component checks are independent of this diagnostic.

The [native check](checks/RootEmission.lean) fixes the empty input, exponent zero and coefficient 12. It includes the full row for an accepting control and all three first-field cases. It uses a host-side cache for simulation only. The transducer has no access to the cache. To run it from a checkout with the pinned toolchain on Linux, use

```sh
lake build ATL:static
lake env lean -c /tmp/RootEmission.c checks/RootEmission.lean
leanc -O3 -o /tmp/RootEmission /tmp/RootEmission.c .lake/build/lib/libatl__formalization_ATL.a
/tmp/RootEmission
```

## Index marker checkpoint

At [238d15d1](https://github.com/david-arruga/atl-lean-formalization/tree/238d15d1dfb99783a55f49310b85288d4d442393), [Preparing the index marker](docs/transducers.md#preparing-the-index-marker) links the high bit to the blank-tape prefix. The ceiling in ClaimCounters now uses twice the state count. This strengthens the numerical premise of routines taking a ceiling bound. The polynomial estimate and all dependent existence proofs were checked again. The word encoding is unchanged. MC-007 remains partial.

Lean 4.33.1 completed 186 clean build jobs with 13 existing linter warnings. Kernel replay matched all 184 modules including the import root. Audit.lean passed 1,084 distinct axiom queries and four type checks. The environment scan covered 8,252 constants from 183 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked six new theorems and seven regressions.

A native diagnostic started the fill and increment routine on every predecessor for state counts 2 through 4,097 with zero, one or five extra digits beyond the marker. All 12,288 cases checked silent execution, the head boundary, the right input marker, the final tape including a sentinel and the return to home.

The cached simulator ran the blank-tape prefix through marker preparation for one control and no extra symbols. It checked the enlarged ceiling, full output, halt, heads and exact equality with the tape snapshot after five output bits except for the single high bit. The per-run coefficients below are one larger than in the root row diagnostic. The theorem gives a uniform coefficient for all words at each fixed reduction. Peak equality compares stages within a run.

| Input | Exponent | Coefficient | States | Marker | Ticks | Peak cells |
|---|---:|---:|---:|---:|---:|---:|
| Empty | 0 | 12 | 1,827 | 2,048 | 6,750,840 | 72 |
| One true bit | 1 | 8 | 10,755 | 16,384 | 34,841,431 | 93 |
| Empty | 2 | 17 | 49,923 | 65,536 | 134,651,540 | 97 |

## Padded index checkpoint

At [ea7d5b93](https://github.com/david-arruga/atl-lean-formalization/tree/ea7d5b93848a52a6ec7a7858b6adabd63ff12aeb), [Padded binary emission](docs/transducers.md#padded-binary-emission) verifies a transducer for any valid index given a prepared register. The representation and the logarithmic capacity bound are proved. The machine starting on blank tape still reaches RootRow.before_successors. MC-007 remains partial.

Lean 4.33.1 completed 185 clean build jobs with 13 existing linter warnings. Kernel replay matched all 183 modules including the import root. Audit.lean passed 1,078 distinct axiom queries and four type checks. The environment scan covered 8,236 constants from 182 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked 17 new theorems and nine marked-index regressions.

A native diagnostic tested every index for bounds 1 through 257 with zero, one and five extra padding digits, for 99,459 cases. Each run constructed the digits numerically, compared the output with putIndex and checked both heads, the upper work boundary, clearing, a sentinel beyond home and the halt at twice the register width plus four ticks. The same executable repeated 8,178 root scans. Timing here is an experimental check.

The root scanner now specializes DigitScan. RootIndex.Path is an abbreviation for a zero-output-word specialization. Code that constructed traces directly should use DigitScan.Path.step and DigitScan.Path.join with explicit output words. The previous root theorems are checked again.

## Root successors checkpoint

At [66fc3192](https://github.com/david-arruga/atl-lean-formalization/tree/66fc31927fcd472c570d5e756a1c2f71f9a0f166), [Ordered root successors](docs/transducers.md#ordered-root-successors) proves move order, endpoints, the numerical target formula, field lengths and agreement with the canonical word through the root row. The nested fold accepts an arbitrary bit consumer. RootRow.before_successors remains the last blank-tape machine theorem. MC-007 remains partial.

Lean 4.33.1 completed 183 clean build jobs with 13 existing linter warnings. Kernel replay matched all 181 modules including the import root. Audit.lean passed 1,061 distinct axiom queries and four type checks. The environment scan covered 8,180 constants from 180 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked ten new theorems and eight regressions.

A separate Lean diagnostic checked 1,440 cases covering 204,480 moves. It varied the number of controls from one to four, extra symbols from zero to two and deadlines from zero to three. It enumerated all assignments of true, false and absent answers for each control set. It recovered coordinates from each linear move number by division and remainder and generated expected bits with testBit from high to low. The result matched the nested encoding, the consumer fold and the canonical successor list on two seed boards. These checks cover word generation only.

## Root row checkpoint

At [adc87169](https://github.com/david-arruga/atl-lean-formalization/tree/adc8716941447bd1585398e40b25aaf8d5a63cad), [Root row fields](docs/transducers.md#root-row-fields) proves exact emission through both root move counts. The proof factors the canonical word at the first successor and preserves the initial register layout and peak space. MC-007 remains partial.

Lean 4.33.1 completed 182 clean build jobs with 13 existing linter warnings. Kernel replay matched all 180 modules including the import root. Audit.lean passed 1,051 distinct axiom queries and four type checks. The environment scan covered 8,149 constants from 179 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked nine new theorems and six regression cases.

The cached transition simulator from the state count checkpoint ran the same three cases from blank tape. It checked the complete output through the root move counts, first halt, both heads and equality of the visited tape and peak with the snapshot after the fixed headers. The coefficients below are per-run choices. The proof gives a uniform coefficient. Each source has one control and no extra work symbols.

| Input | Exponent | Bank coefficient | States | Owner moves | Added bits | Ticks | Peak cells |
|---|---:|---:|---:|---:|---:|---:|---:|
| Empty | 0 | 11 | 1,827 | 24 | 28 | 4,258,277 | 67 |
| One true bit | 1 | 7 | 10,755 | 48 | 52 | 21,178,628 | 83 |
| Empty | 2 | 16 | 49,923 | 96 | 100 | 86,963,063 | 92 |

## Root index checkpoint

At [9434b609](https://github.com/david-arruga/atl-lean-formalization/tree/9434b6098276f0302d4c108ab5fd64a6b5c5dd1d), [Binary root index](docs/transducers.md#binary-root-index) proves that one transducer emits the whole prefix preceding the rows from blank tape. The state count is recomputed because unary output consumed it. The scan removes the padding and clears the scratch digits. MC-007 remains partial.

Lean 4.33.1 completed 181 clean build jobs with 13 existing linter warnings. Kernel replay matched all 179 modules including the import root. Audit.lean passed 1,042 distinct axiom queries and four type checks. The environment scan covered 8,126 constants from 178 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked eleven new theorems and six regression cases.

A native diagnostic ran the scanner for every width d from 1 through 12 and every Q from 2 through 2^d, for 8,178 cases. It checked the output, halt after 2d + 4 ticks, head positions, tape contents including a sentinel and the upper work boundary. These timing checks are experimental.

The cached transition simulator from the state count checkpoint ran the same three inputs through the root field. It checked the output, halt, heads and equality of the visited tape and peak with the snapshot after the fixed headers. The coefficients here are per-run choices. The proof gives a uniform coefficient. Recomputing Q increases the tick count while preserving the previous peak.

| Input | Exponent | Bank coefficient | States | Root bits | Ticks | Peak cells |
|---|---:|---:|---:|---:|---:|---:|
| Empty | 0 | 11 | 1,827 | 11 | 4,246,878 | 67 |
| One true bit | 1 | 7 | 10,755 | 14 | 21,150,825 | 83 |
| Empty | 2 | 16 | 49,923 | 16 | 86,897,140 | 92 |

## State count checkpoint

At [030131cf](https://github.com/david-arruga/atl-lean-formalization/tree/030131cf9bbde17fd17a9efdf6ec3e56efeba4ac), [State count](docs/transducers.md#state-count) discharges the prepared-count assumption for the third header. One machine per source size, alphabet size, bank coefficient and exponent writes the three headers on every input for the chosen coefficient. The peak work space equals the initializer's peak. MC-007 remains partial.

Lean 4.33.1 completed 180 clean build jobs with 13 existing linter warnings. Kernel replay matched all 178 modules including the import root. Audit.lean passed 1,031 distinct axiom queries and four type checks. The environment scan covered 8,067 constants from 177 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked the six new public theorems and five arithmetic regressions.

A native diagnostic simulated the transition function with a cache keyed by control, input position and work symbol. For one control state and no extra source symbols it checked exact header bits, halt, both heads and equality of the entire visited tape and peak with the snapshot after five output bits. The cache and array belong to the simulator. The coefficients below were chosen for individual runs. The uniform coefficient is existential in the proof.

| Input | Exponent | Bank coefficient | States | Ticks | Peak cells |
|---|---:|---:|---:|---:|---:|
| Empty | 0 | 11 | 1,827 | 2,185,957 | 67 |
| One true bit | 1 | 7 | 10,755 | 11,003,414 | 83 |
| Empty | 2 | 16 | 49,923 | 45,625,263 | 92 |

## Unary output checkpoint

At [337e0153](https://github.com/david-arruga/atl-lean-formalization/tree/337e015337f0777bd3db64dc9df08eafbaa4716f), [Unary header output](docs/transducers.md#unary-header-output) proves exact append, clearing and space preservation. The state header theorem requires the correct count in slot 3 and the first two headers already written. This is a transducer lemma for the chosen encoding in MC-007.

Lean 4.33.1 completed 179 clean build jobs with 13 existing linter warnings. Kernel replay matched all 177 modules including the import root. Audit.lean passed 1,025 distinct axiom queries and four type checks. The environment scan covered 8,019 constants from 176 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked the ten new theorems and repeated six regressions.

A native diagnostic ran 126 cases across slots 1 through 3, three inputs and values from zero through the smaller of 16 and the largest representable value. It used a nonzero sentinel in slot 0. Another 31 cases linked the clock base, fixed headers and unary output on all binary inputs of lengths zero through four. They checked output, clearing, heads and peak space using the marked input length m + 2 as the test value. The state count computation remains open.

## Fixed output checkpoint

At [9bf80c33](https://github.com/david-arruga/atl-lean-formalization/tree/9bf80c33219a41a7139cfda23aa132a8edb04777), [Fixed-word output](docs/transducers.md#fixed-word-output) implements arbitrary fixed words on the transducer. The blank-tape prefix theorem uses the actual counter initializer. The payload theorem assumes that the preceding writer has produced all required fields up to the formula.

Lean 4.33.1 completed 178 clean build jobs with 13 existing linter warnings. Kernel replay matched all 176 modules including the import root. Audit.lean passed 1,015 distinct axiom queries and four type checks. The environment scan covered 8,001 constants from 175 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked the twelve new theorems and repeated seven regressions.

A native diagnostic linked a machine that writes a work marker, moves both heads and emits a zero to every binary word of lengths zero through seven on three inputs. All 765 runs checked every intermediate prefix, the halt label condition, heads, marker and space. Another 21 runs started with blank tape on all words of lengths zero through two at exponents 0, 1 and 2. They checked the five header emissions after initialization, silence before them, timing, heads and unchanged peak space. Those runs refreshed the visited tape prefix every 32 ticks with a blank suffix.

## Challenge rows checkpoint

At [87c3e0cf](https://github.com/david-arruga/atl-lean-formalization/tree/87c3e0cf4f89b78250b4086e60c60ed27d57b5ba), [Ordered challenge rows](docs/claim-numbering.md#ordered-challenge-rows) proves the last interval, the three premise targets and equality of the complete abstract row traversal. Four ordering helpers in ClaimRows now support both blocks. The writer machine still needs to emit the specified bits.

Lean 4.33.1 completed 177 clean build jobs with 13 existing linter warnings. Kernel replay matched all 175 modules including the import root. Audit.lean passed 1,003 distinct axiom queries and four type checks. The environment scan covered 7,973 constants from 174 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked the 26 newly public theorems and repeated seven regressions.

A native diagnostic compared challenge order to the full decoder, checked absence of input requests and compared the concatenation of the three blocks to the complete ID range. All 24 combinations of n = 0–2, a = 0–1 and H = 0–3 passed. A second check compared the complete row bit arrays with a nonempty prefix for a one-control halted machine on every binary word of lengths zero through two at horizons 0, 1 and 2. All 21 comparisons passed. These checks cover the table rows only. The outer encoding headers and formula suffix belong to the surrounding frame.

## Claim rows checkpoint

At [5cb95598](https://github.com/david-arruga/atl-lean-formalization/tree/5cb955983a48d44d9694c9b3b78d3db693f14c2a), [Ordered claim rows](docs/claim-numbering.md#ordered-claim-rows) proves the interval, uniqueness, inverse numbering and order of all claim IDs. The nested fold shares an optional input symbol across the cell codes and agrees with the indexed specification. The link to the silent machine establishes a dispatch at each pair entry.

Lean 4.33.1 completed 176 clean build jobs with 13 existing linter warnings. Kernel replay matched all 174 modules including the import root. Audit.lean passed 977 distinct axiom queries and four type checks. The environment scan covered 7,917 constants from 173 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked the sixteen new public theorems and repeated six regressions.

A native diagnostic compared the ordered IDs with an independent filter over all decoded states for 24 parameter combinations (n = 0–2, a = 0–1, H = 0–3). It also compared the complete bit arrays of both abstract folds on all seven binary words of lengths zero through two at horizons 0, 1 and 2, using a single-control halted machine. All 24 order and 21 bit comparisons passed. These small diagnostics include the empty challenge block and do not measure writer space.

## Pair traversal checkpoint

At [264bb6a5](https://github.com/david-arruga/atl-lean-formalization/tree/264bb6a520a81c2069e768e0dda4ddbe09eca9fc), [Pair traversal](docs/transducers.md#pair-traversal) connects the initialized tape to the first halt of the complete pair loop. The coverage and uniqueness statements refer to entries into the loop body. The call count excludes initialization and differs from the number of transducer ticks.

Lean 4.33.1 completed 175 clean build jobs with 13 existing linter warnings. Kernel replay matched all 173 modules including the import root. Audit.lean passed 961 distinct axiom queries and four type checks. The environment scan covered 7,872 constants from 172 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked the fifteen new public theorems and repeated five order regressions for horizons 0, 1, 3, 7 and 31.

The [native regression](checks/PairTraversal.lean) used exponent zero and width multipliers 4 and 2 for the empty word and the one-bit word 0 respectively. Both runs compared all 16 body entries to an independent bank layout and checked the final counters, work interval, head positions, silence and unchanged peak space after initialization. The harness refreshed the visited prefix every 32 ticks with a blank suffix. Its concrete widths suffice for these executions. The uniform capacity statement is proved separately by `complete`.

To reproduce the native regression from the repository root on Linux, run

```sh
lake build ATL:static
lake env lean -c .lake/PairTraversal.c checks/PairTraversal.lean
lake env leanc -O2 -o .lake/check-pairs .lake/PairTraversal.c .lake/build/lib/libatl__formalization_ATL.a
.lake/check-pairs
```

## Address boundary checkpoint

At [48c59fb5](https://github.com/david-arruga/atl-lean-formalization/tree/48c59fb5c7162a1032a79eb262236a473f09c4f0), [Address boundary](docs/transducers.md#address-boundary) generalizes the reversible comparison in TimeBoundary. The time and address comparisons share the same reference subtraction and single decrement proofs. A valid incoming pair and the stream capacity suffice for one automatic step.

Lean 4.33.1 completed 174 clean build jobs with 13 existing linter warnings. Kernel replay matched all 172 modules including the import root. Audit.lean passed 946 distinct axiom queries and four type checks. The environment scan covered 7,827 constants from 171 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked the nine new theorems and repeated four regressions.

A native diagnostic on the empty word used exponents 0, 1 and 2, covering all three register layouts. Each layout tested equality at addresses 0, W−1, W and W+1 and automatic advancement at addresses 0 and W−1 at times 0 and H. All 24 runs passed. The oracle independently decoded the next linear index by division and remainder. Tests checked the exit, both heads, work interval, silence and allocated tape. Every 32 ticks the diagnostic copied the bank prefix and retained a blank suffix.

## Time boundary checkpoint

At [124ad74f](https://github.com/david-arruga/atl-lean-formalization/tree/124ad74f439b4350c8f977b057c88bf0f019602e), [Time boundary](docs/transducers.md#time-boundary) proves a nondestructive successor comparison, specializes it to H+1 and combines it with rollover. The caller still supplies the address boundary.

Lean 4.33.1 completed 173 clean build jobs with 13 existing linter warnings. Kernel replay matched all 171 modules including the import root. Audit.lean passed 937 distinct axiom queries and four type checks. The environment scan covered 7,787 constants from 170 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked the six new theorems and repeated six regressions.

A native diagnostic used the empty word, 1 and 01 at exponents 0, 1 and 2. For each combination it tested every time from zero through H+2 and combined rollover at times zero and H. All 116 runs passed. An independent parity calculation placed the counters and clock. The diagnostic checked the exact bank, the Boolean exit, both heads, work interval and silence. Every 32 ticks it copied the bank prefix and retained a blank suffix.

## Advance checkpoint

At [f507091e](https://github.com/david-arruga/atl-lean-formalization/tree/f507091e762e406d10963dfefe1c7966d3894e5e), [Claim counter advances](docs/transducers.md#claim-counter-advances) proves the coordinate order, isolated increments and the transition from a known last address to the next time at address zero. Detecting the boundary remains open.

Lean 4.33.1 completed 172 clean build jobs with 13 existing linter warnings. Kernel replay matched all 170 modules including the import root. Audit.lean passed 931 distinct axiom queries and four type checks. The environment scan covered 7,751 constants from 169 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked the ten new theorems and repeated five regressions.

A native diagnostic covered all seven binary words of lengths zero through two and exponents 0, 1 and 2. At distinct times from 0, H−1 and H it tested both increments at addresses 0, 1, W−2 and W−1, plus rollover at W−1. All 540 runs passed. The test initialized a bank with the input head on the right marker, computed the slot arrangement by parity and checked the allocated tape, the exit flag, head positions, work interval and silence. Every 32 ticks it copied the bank prefix and retained a blank suffix.

## Initialization checkpoint

At [732e1439](https://github.com/david-arruga/atl-lean-formalization/tree/732e143968f3e47cf73aaf7cfb6158958cc9456c), [Initial claim counters](docs/transducers.md#initial-claim-counters) links the deadline machine to a guarded countdown and the first claim probe. The public result starts from blank tape. No rows have been emitted.

Lean 4.33.1 completed 171 clean build jobs with 13 existing linter warnings. Kernel replay matched all 169 modules including the import root. Audit.lean passed 921 distinct axiom queries and four type checks. The environment scan covered 7,707 constants from 168 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked the six new theorems and repeated five regressions.

A native diagnostic checked the entire run through the first probe. All seven binary words of lengths zero through two were tested at exponents 0, 1 and 2 against each of the three possible first-cell values. All-true words of lengths 3–5, 7–9 and 15–17 were tested at exponents 0 and 1, plus the empty word at exponent 3. All 82 runs passed. The diagnostic copied the visited tape prefix every 32 ticks with a blank suffix. It compared the exit label, both heads, allocated tape, silence and peak space against an oracle using a repeated all-ones bound and ordinary parity.

## Address checkpoint

At [321489f6](https://github.com/david-arruga/atl-lean-formalization/tree/321489f6e4f3370cd2e06e195970c68ac2826982), [Claim address](docs/transducers.md#claim-address) reads the preserved index using the zero time register as workspace, restores the incoming tape and selects the continuation for the claim. The proof reuses the newly public lemma `PreservingAdd.agree_digits`.

Lean 4.33.1 completed 170 clean build jobs with 13 existing linter warnings. Kernel replay matched all 168 modules including the import root. Audit.lean passed 915 distinct axiom queries and four type checks. The environment scan covered 7,676 constants from 167 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked the six new theorems and the exposed helper and repeated six regressions.

A native diagnostic covered all 15 binary words of lengths zero through three, exponents 0, 1 and 2, times 0 and 1 and every index from zero through the length plus two. All 474 runs passed. An independent parity calculation placed the deadline and counters. The oracle compared the final tape, continuation flag, head positions, work interval and silence. The positive-time runs also checked that the input head never moved.

## Dispatch checkpoint

At [41a34b9a](https://github.com/david-arruga/atl-lean-formalization/tree/41a34b9ac498ff05096b225a7065c0ed9df20a7c), [Probe dispatch](docs/transducers.md#probe-dispatch) links the three lookup exits to silent continuations and skips the scan for rows without a request. The claim gate reads a prepared time register. A requested address must already be in slot 3.

Lean 4.33.1 completed 169 clean build jobs with 13 existing linter warnings. Kernel replay matched all 167 modules including the import root. Audit.lean passed 908 distinct axiom queries and four type checks. The environment scan covered 7,651 constants from 166 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked the eleven new theorems and repeated six regressions.

A native diagnostic tested every binary word of lengths zero through four, every index from zero through the length plus two, times 0, 1 and 3, and both the time gate and unconditional bypass. All 1,146 runs passed. The three continuations used distinct combinations of tape updates and Boolean exits. Tests compared the allocated tape, the exit, both final heads, silence and work bounds. They checked that the input cursor stayed at zero throughout skipped scans.

## Lookup checkpoint

At [f3d83345](https://github.com/david-arruga/atl-lean-formalization/tree/f3d83345c744fd9424b7e309f7a7ecc86726da1c), [Indexed input lookup](docs/transducers.md#indexed-input-lookup) connects the actual three halting labels to the stream probe for a prepared time-zero request. No index-loading or row-output cost is included here.

Lean 4.33.1 completed 168 clean build jobs with 13 existing linter warnings. Kernel replay matched all 166 modules including the import root. Audit.lean passed 897 distinct axiom queries and four type checks. The environment scan covered 7,590 constants from 165 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked ten new theorem names and repeated six regressions.

A native diagnostic ran the unmodified tick function on every binary word of lengths zero through four, with the index in each of slots 1, 2 and 3 and every index from zero through the word length plus three. All 666 runs passed. The oracle compared the decoded answer to optional list indexing, checked the work head interval, both final head positions and silence, and compared the allocated tape to a cleared bank with a nonzero sentinel in slot zero.

## Deadline checkpoint

At [01bb20c5](https://github.com/david-arruga/atl-lean-formalization/tree/01bb20c5aedd2623ba47aee61531f0b00a5adcf4), [Game deadline](docs/transducers.md#game-deadline) computes the precise horizon used by the numbered game. The existing binary tape lemmas `same`, `marker` and `overwrite` are now public for reuse. Their statements and proofs are unchanged.

Lean 4.33.1 completed 167 clean build jobs with 13 existing linter warnings. Kernel replay matched all 165 modules including the import root. Audit.lean passed 887 distinct axiom queries and four type checks. The environment scan covered 7,517 constants from 164 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked the 11 new theorems and three exposed helpers and repeated five regressions.

A native diagnostic checked all 15 binary words of lengths zero through three at exponents zero through two, the empty word at exponent three and all-true words of lengths 4–9 and 13–17 at exponents zero and one. All 68 runs passed. Every 32 ticks it copied the visited tape prefix and retained a blank suffix. The oracle iterated h ↦ 2h+1 from 1 to the first value covering the length and budget. It checked the allocated tape, both heads, silence and peak space after allocation.

## Power checkpoint

At [f1a2b2ec](https://github.com/david-arruga/atl-lean-formalization/tree/f1a2b2ec23dc10a7f62d51100e35399fe9e58915), [Fixed power](docs/transducers.md#fixed-power) computes the exact time budget for the source machine. The reduction still requires conversion to the game horizon and generation of the encoded game within the space bound.

Lean 4.33.1 completed 166 clean build jobs with 13 existing linter warnings. Kernel replay matched all 164 modules including the import root. Audit.lean passed 873 distinct axiom queries and four type checks. The environment scan covered 7,412 constants from 163 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked all five new public theorems and repeated four regressions. A separate native diagnostic refreshed the tape representation every 32 ticks by copying all visited cells and retaining a blank suffix. It ran all 15 binary words of lengths zero through three at each exponent from zero through two, plus the empty word at exponent three. All 46 checks passed. They compared the allocated cells with direct powers and arithmetic parity, checked both heads, tested silence and compared peak space before and after allocation ended.

## Base checkpoint

At [4d2b5f20](https://github.com/david-arruga/atl-lean-formalization/tree/4d2b5f20e20644eb4a5ee67c6546e1b3fa8d8bc7), [Polynomial clock base](docs/transducers.md#polynomial-clock-base) computes m+2 from blank tape, using the existing register allocation and a backward scan of the marked input. Every required power fits the same width. Computing the powers and the game deadline remains pending.

Lean 4.33.1 completed 165 clean build jobs with 13 existing linter warnings. Kernel replay matched all 163 modules including the import root. Audit.lean passed 868 distinct axiom queries and four type checks. The environment scan covered 7,367 constants from 162 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked the 11 new public theorem names and repeated five regressions, including a deliberately undersized register that takes the failure exit.

A separate diagnostic covered all words of lengths zero through four, width multipliers 2 and 3, and each target strictly left of home slots 1, 2 and 3. All 372 runs passed. Another 15 alternating inputs tested lengths 5–9, 13–17 and 29–33. The checks counted increment calls and compared cursor positions, the final tape, success label, output silence, head interval and unchanged space after allocation.

## Multiplication checkpoint

At [0b9fc5e8](https://github.com/david-arruga/atl-lean-formalization/tree/0b9fc5e8e5b267fa623f38ee31b91ee8ff62a371), [Multiplication and accumulation](docs/transducers.md#multiplication-and-accumulation) use the remaining multiplier as a decreasing rank. The outer loop terminates even if the accumulator wraps. The complete writer for MC-007 remains pending.

Lean 4.33.1 completed 164 clean build jobs with 13 existing linter warnings. Kernel replay matched all 162 modules including the import root. Audit.lean passed 857 distinct axiom queries and four type checks. The environment scan covered 7,310 constants from 161 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked all 12 new public theorem names and repeated seven regressions.

A separate diagnostic covered all 73 triples of operand values at widths zero through two, including 28 sums at or above capacity. It also checked all 24 slot orders at width three with X = 2, Y = 3 and Z = 1. Each run checked the outer body count, the modular result, the visited interval, input position, silence and final tape. Another 14 runs started from blank tape on all words of lengths zero through two with width multipliers 1 and 2. They allocated five slots, initialized both operands to one and computed the product without increasing space during multiplication.

## Addition checkpoint

At [1c821def](https://github.com/david-arruga/atl-lean-formalization/tree/1c821def82b42801cfc3c96dd23ad91679d3b842), [Source-preserving addition and copying](docs/transducers.md#source-preserving-addition-and-copying) combine a counted update of three slots with the earlier two-slot transfer. The source and workspace are restored even on destination overflow. The complete writer for MC-007 remains pending.

Lean 4.33.1 completed 163 clean build jobs with 13 existing linter warnings. Kernel replay matched all 161 modules including the import root. Audit.lean passed 845 distinct axiom queries and four type checks. The environment scan covered 7,255 constants from 160 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked all 13 new public theorem names and repeated seven regressions.

A separate diagnostic covered every pair of values at widths zero through three and all six orders of the three slots. All 510 runs, including 210 sums exceeding capacity, matched modular arithmetic, the visited interval, input position, silence and the expected final tape. Another 124 runs started from blank tape with all words of lengths zero through four and multipliers 0, 1, 2 and 3. They allocated four slots, incremented the first and copied its contents to the second without increasing space during the copy. A zero-width increment wraps to zero.

## Transfer checkpoint

At [2760f30f](https://github.com/david-arruga/atl-lean-formalization/tree/2760f30f1dd5a9712f1113fc01ade8a3c104c0a0), [Counted register transfer](docs/transducers.md#counted-register-transfer) combines the zero test, decrement, increment and ranked iteration. The exact-sum theorem requires a representable sum. The modular theorem also covers overflow. The complete writer for MC-007 remains pending.

Lean 4.33.1 completed 162 clean build jobs with 13 existing linter warnings. Kernel replay matched all 160 modules including the import root. Audit.lean passed 832 distinct axiom queries and four type checks. The environment scan covered 7,197 constants from 159 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked the 17 newly public theorem names and repeated seven regressions.

A separate diagnostic covered every pair of values at widths zero through four with both physical orders of the source and destination. All 682 runs, including 310 sums exceeding capacity, matched modular arithmetic, the number of zero tests, the head interval, the input position, silence and the expected final tape. Another 93 runs started from blank tape with all words of lengths zero through four and multipliers 1, 2 and 3. They allocated three slots, incremented the first and transferred its unit to the second without increasing space during transfer.

## Decrement checkpoint

At [fb9cf415](https://github.com/david-arruga/atl-lean-formalization/tree/fb9cf415bb8b84ec5f4c47215d6d8a035e666b54), [Decrement with borrow](docs/transducers.md#decrement-with-borrow) recodes the work symbols of the existing increment routine. The proof covers local and fixed-distance calls, other slots, and the composed increment-decrement operation. MC-007 remains partial.

Lean 4.33.1 completed 161 clean build jobs with 13 existing linter warnings. Kernel replay matched all 159 modules including the import root. Audit.lean passed 815 distinct axiom queries and four type checks. The environment scan covered 7,122 constants from 158 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked all 25 new public theorem names and repeated nine regressions.

A separate diagnostic covered every integer at widths zero through eight and distances 0, 1, 2 and 4. All 4,088 decrement and round-trip runs matched the expected modular arithmetic, result bit, final tape, head interval, input position and silence. Another 558 runs started from blank tape with all words of lengths zero through four, multipliers 0, 1 and 2, target slots 0 and 1, and distances 1 through 3. Each reported borrow, filled the selected digits with ones and preserved the previously visited space.

## Iteration checkpoint

At [cd8875ea](https://github.com/david-arruga/atl-lean-formalization/tree/cd8875ea577bbef6500519809a6fc812542e14f5), [Terminating register loops](docs/transducers.md#terminating-register-loops) combine a reusable decreasing-rank rule with a finite control that restarts on false. The increment example establishes termination and space preservation. A full cycle from zero can be expensive in time. The complete writer for MC-007 remains pending.

Lean 4.33.1 completed 160 clean build jobs with 13 existing linter warnings. Kernel replay matched all 158 modules including the import root. Audit.lean passed 790 distinct axiom queries and four type checks. The environment scan covered 7,060 constants from 157 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked the 12 newly public theorem names and repeated six regressions.

A separate diagnostic counted entries to the increment routine for every value at widths zero through five and distances one through three. All 189 runs matched the predicted call count, carry flag, visited interval, input position, silence and final tape. Another 120 runs started from blank tape with all words of lengths zero through three, multipliers 0 and 1, target slots 0 and 1, and distances 1 and 2. Each returned to the starting marker with the allocated tape unchanged and no additional space after allocation.

## Branch checkpoint

At [16be5530](https://github.com/david-arruga/atl-lean-formalization/tree/16be55303dd9098ce6620c4376192c968e04a0e2), [Conditional register operations](docs/transducers.md#conditional-register-operations) use a test result to select one of two finite continuations. The branch proof accepts arbitrary stored digits. The blank-tape corollary exercises the true branch because all newly allocated slots are zero. MC-007 remains partial.

Lean 4.33.1 completed 159 clean build jobs with 13 existing linter warnings. Kernel replay matched all 157 modules including the import root. Audit.lean passed 778 distinct axiom queries and four type checks. The environment scan covered 7,012 constants from 156 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked all 15 new public theorem names and repeated eight regressions.

A separate diagnostic tested both physical orders of the test and target slots for every pair of values of widths zero through six. All 10,922 runs matched integer arithmetic, the carry flag, final tape and head position, the visited interval, input position and silence. Another 837 blank-tape runs covered all binary words of lengths zero through four, multipliers 0, 1 and 2, and all ordered choices of test and target among three slots, including identical indices. They checked the final label, marker, tape and unchanged space after allocation.

## Access checkpoint

At [2d8310b1](https://github.com/david-arruga/atl-lean-formalization/tree/2d8310b1400860c38953a7f5d687cbd98f6c7331), [Fixed-distance register calls](docs/transducers.md#fixed-distance-register-calls) combine two-way movement with increment or zero test. A pair of return scans carries the result in finite control. MC-007 remains partial until the full stream is implemented within the space bound.

Lean 4.33.1 completed 158 clean build jobs with 13 existing linter warnings. Kernel replay matched all 156 modules including the import root. Audit.lean passed 763 distinct axiom queries and four type checks. The environment scan covered 6,949 constants from 155 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked all 11 new public theorem names and repeated nine regressions.

A separate diagnostic covered every integer at widths zero through eight, both operations and distances 0, 1, 2 and 4. All 4,088 calls matched the expected result bit, integer arithmetic, head interval, input position, output and tape contents. Another 1,116 runs started from blank tape with all words of lengths zero through four, multipliers 0, 1 and 2, target slots 0 and 1, distances 1 through 3 and both operations. Each halted at the expected marker with the correct flag and unchanged space after allocation.

## Movement checkpoint

At [b9cb7c34](https://github.com/david-arruga/atl-lean-formalization/tree/b9cb7c34fdf3fd7d5f49f7e9ab63aace747238ae), [Two-way register navigation](docs/transducers.md#two-way-register-navigation) works for arbitrary register contents, including zero width. The combined blank-tape machine allocates at least two registers, visits the penultimate marker and returns to the last. MC-007 remains partial.

Lean 4.33.1 completed 157 clean build jobs with 13 existing linter warnings. Kernel replay matched all 155 modules including the import root. Audit.lean passed 752 distinct axiom queries and four type checks. The environment scan covered 6,864 constants from 154 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked all 12 new public theorem names and repeated six regressions.

A separate diagnostic checked both directions at offsets zero and five for every pair of equal-width bit strings of widths zero through five. All 5,460 walks matched the expected head positions, tape contents, input position, silence and halt. A second check ran the combined machine from blank tape on every binary word of lengths zero through five with 2, 3 or 5 registers and multipliers 0, 1, 2 or 4. All 756 runs reached the penultimate marker and returned with unchanged space and the expected final tape.

## Adjacent checkpoint

At [633a69da](https://github.com/david-arruga/atl-lean-formalization/tree/633a69dac174a337ec13fb0334d7847f6f86549b), [Adjacent registers](docs/transducers.md#adjacent-registers) generalize the digit loop to arbitrary offsets and initial target widths. The blank-tape construction handles any fixed positive register count. The complete writer for MC-007 is still pending.

Lean 4.33.1 completed 156 clean build jobs with 13 existing linter warnings. Kernel replay matched all 154 modules including the import root. Audit.lean passed 740 distinct axiom queries and four type checks. The environment scan covered 6,793 constants from 153 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked the 15 newly public theorem names and repeated six regressions, including a nonzero source at offset three with nonblank preceding cells.

A separate diagnostic exercised 1, 2, 3 and 5 registers with multipliers 0, 1, 2 and 4. Each combination covered every binary word of lengths zero through six and all-zero words immediately below, at and above lengths 8, 16 and 32. All 2,176 runs passed after correcting the expected visited-cell count in the zero-width case. When an extra zero-width register is appended the final blank delimiter remains unvisited. This saves one cell relative to the upper bound. The formal theorem uses the upper bound throughout.

## Allocation checkpoint

At [714919a3](https://github.com/david-arruga/atl-lean-formalization/tree/714919a3cf026e04f15b8ba2f44f593eb24e6d54), [Dynamic scratch allocation](docs/transducers.md#dynamic-scratch-allocation) reaches the capacity required by the stream ceiling for one register. The proof concerns the chosen transducer model. MC-007 remains partial until the full reduction meets the space bound.

Lean 4.33.1 completed 155 clean build jobs with 13 existing linter warnings. Kernel replay matched all 153 modules including the import root. Audit.lean passed 725 distinct axiom queries and four type checks. The environment scan covered 6,701 constants from 152 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked the seven newly public theorem names and repeated six regressions including empty input, zero block size and length digits of both values.

A separate diagnostic exercised block sizes 0, 1, 2, 5 and 16. For each size it ran every binary word of lengths zero through eight and all-zero words immediately below, at and above lengths 16, 32, 64 and 128. All 2,615 runs halted silently with the expected heads, markers, restored length, zero register and blank delimiters. They visited d+c(d+1)+4 cells. The formal theorem establishes an upper bound.

## Padding checkpoint

At [28946f76](https://github.com/david-arruga/atl-lean-formalization/tree/28946f7659de09765c202f2c937d10cf54a5f9bd), [Scratch marker and padding](docs/transducers.md#scratch-marker-and-padding) establish the first c zero bits from blank tape. The extension proof accepts arbitrary pre-existing digits on a blank suffix. The finite control still needs to call this block once per length digit. MC-007 remains partial.

Lean 4.33.1 completed 154 clean build jobs with 13 existing linter warnings. Kernel replay matched all 152 modules including the import root. Audit.lean passed 718 distinct axiom queries and four type checks. The environment scan covered 6,562 constants from 151 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked all nine new public theorems. Six regressions cover empty input, zero block size, nonempty inputs and extension of an existing nonzero register at offset three.

A separate diagnostic exercised block sizes 0, 1, 2, 5 and 16. For each size it ran every binary word of lengths zero through eight and all-zero words immediately below, at and above lengths 16, 32, 64 and 128. All 2,615 runs halted silently with the expected heads, markers, length digits, zero bits and blank delimiters. They visited d+c+4 cells. The formal theorem gives this upper bound.

## Navigation checkpoint

At [a08cfc03](https://github.com/david-arruga/atl-lean-formalization/tree/a08cfc03e471ee04be67cbdd8ecb4ff5af8e299b), [Length continuation and navigation](docs/transducers.md#continuation-and-navigation) preserves the register and input position, with exact space d+3 including the first free cell. The [capacity bound](docs/claim-numbering.md#counter-bounds-and-proof-boundary) uses the computed width d. MC-007 remains partial until the full stream is implemented with bounded work space.

Lean 4.33.1 completed 153 clean build jobs with 13 existing linter warnings. Kernel replay matched all 151 modules including the import root. Audit.lean passed 709 distinct axiom queries and four type checks. The environment scan covered 6,471 constants from 150 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked all nine new public theorems and repeated five examples covering lengths zero through four.

A separate diagnostic ran all binary words of lengths zero through nine and one alternating word per length from 10 through 257, totalling 1,271 runs. It compared the final digits to the integer length, checked both heads, silence and halt, and counted visited cells and ticks. All runs used exactly d+3 cells and added 2d+5 ticks to the [length calculation](#length-checkpoint). The tick count is an experimental check.

## Length checkpoint

At [e2d137ef](https://github.com/david-arruga/atl-lean-formalization/tree/e2d137efb8317775adac09f8b9e0d983f06bd7d1), [Input length](docs/transducers.md#input-length-from-blank-tape) is computed from a blank work tape. The bound includes marker installation, carry propagation and extension of the register. MC-007 remains partial because this machine stops before the remaining registers and output are built.

Lean 4.33.1 completed 152 clean build jobs with 13 existing linter warnings. Kernel replay matched all 150 modules including the import root. Audit.lean passed 700 distinct axiom queries and four type checks. The environment scan covered 6,408 constants from 149 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked all 13 new public theorems and repeated five examples covering lengths zero through four.

A separate diagnostic ran all binary words of lengths zero through nine and one alternating word per length from 10 through 257, totalling 1,271 runs. It compared the final tape with the bits of the integer length, checked both heads, silence and halt, and counted visited cells and ticks. The expected tick count starts at two for setup and halt. At increment j starting from one, add 4+2r ticks for r trailing zero bits of j and another 3+2r if j is a power of two. This timing check is experimental.

## Control checkpoint

At [be8e03f9](https://github.com/david-arruga/atl-lean-formalization/tree/be8e03f932c55ec32258eb7280a5d6622ff21329), [Register control](docs/transducers.md#register-control) redirects the two flag exits of each routine into a shared transducer. The space theorem assumes a reachable entry with the specified register. General allocation from a blank tape remains open.

Lean 4.33.1 completed 151 clean build jobs with 13 existing linter warnings. Kernel replay matched all 149 modules including the import root. Audit.lean passed 687 distinct axiom queries and four type checks. The environment scan covered 6,334 constants from 148 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked all nine new public theorems. Three regressions start from a blank tape, emit one bit, install a one-bit register and verify first halt, output, input position, work tape and space for early return, ordinary increment and overflow.

A separate diagnostic covered all four choices of which test flags trigger increment, for every value at widths 0 through 9 (4,092 runs). The input head was on the right endmarker and the register at offset two had nonblank neighbours. It checked the head interval, input position and silence on each tick up to 4w+6 ticks including frozen ticks, then compared the exit label and tape against an integer calculation.

## Register checkpoint

At [c25e60a3](https://github.com/david-arruga/atl-lean-formalization/tree/c25e60a3bb7cd45fbf654440e38cddc97d3e8882), [Work-tape counters](docs/transducers.md#binary-registers) implement increment and zero test from a prepared layout. The operational theorem quantifies over every offset, surrounding tape, input position and digit string, including the empty string. MC-007 remains partial.

Lean 4.33.1 completed 150 clean build jobs with 13 existing linter warnings. Kernel replay matched all 148 modules including the import root. Audit.lean passed 678 distinct axiom queries and four type checks. The environment scan covered 6,283 constants from 147 modules below the root, with no project axioms or dependencies outside the standard three. A standalone import checked all 14 new public theorem names and repeated the five register examples in Audit.lean.

A separate diagnostic exercised both machines for every value at widths 0 through 9 (2,046 runs). It placed the marker at offset two with nonblank neighbours, held the input head on the right endmarker, and ran 2w+3 ticks at width w, including frozen ticks after halt. It checked the head interval, absence of output and input position at every step, then compared final control, head and surrounding tape with digits read by Nat.testBit from the expected integer.

## Stream checkpoint

At [74d40a79](https://github.com/david-arruga/atl-lean-formalization/tree/74d40a79ec686d02dd196e375f486093f1931593), [sequential emission](docs/claim-numbering.md#sequential-emission) is verified for both owners, all input words, all bit consumers and initial consumer states. The state and move counters have logarithmic width. At most one input position per row is needed once the horizon is known. MC-007 remains partial until the transducer implementation and space proof are complete.

Lean 4.33.1 completed 149 clean jobs with 13 existing linter warnings. Audit.lean passed 664 distinct axiom queries, four type queries and the new regressions. A standalone import checked the 18 new public theorem names and repeated the cases. Replay matched 147 modules including the root and nine examples. The [environment scan](docs/audit-2026-12-13.md#whole-environment-scan) with the three extra example imports in the co-strategy record covered 6,143 constants from 146 modules below the root. No project axioms or dependencies beyond the standard three were found.

The audit checks time-zero and challenge rows, empty input, an out-of-range probe and a consumer with nonzero initial state. A separate diagnostic used two one-control machines that immediately accept or reject, exponent zero and each of the empty word, 0 and 1. Each of the six 320,527-bit streams agreed with both the original Lean encoder and a Python enumeration of the state blocks, all successors and the literal query bits.

## Transducer checkpoint

At [7fc34519](https://github.com/david-arruga/atl-lean-formalization/tree/7fc3451977af6630aee6a5cf2cd6b27dee74709d), [logarithmic-space transducers](docs/transducers.md) have a visited-cell specification and a proof that total logarithmic-space maps have polynomial time and output length in this model. The identity map has a one-cell implementation. The implication from a log-space implementation of the numbered word map to P-hardness is proved. Its premise remains open, so MC-007 stays partial.

Lean 4.33.1 completed 145 clean build jobs with 13 existing linter warnings. Audit.lean passed 646 distinct axiom queries, four type queries and the new regressions. A standalone import checked the 25 new public theorem names and repeated the cases. Replay matched 143 modules including the root and nine examples. The [environment scan](docs/audit-2026-12-13.md#whole-environment-scan) with the three extra example imports in the co-strategy record covered 6,010 constants from 142 modules below the root. No project axioms or dependencies beyond the standard three were found.

The audit covers both markers on empty input, an immediate halt, movement over blank cells and a loop emitting a bit every tick. A separate diagnostic checked the copier on all 2,047 binary words of lengths zero through ten. For each length m it compared the output prefix, input position, halt flag and work space at every time from zero through m+4. All 28,669 observations agreed.

## Numbering checkpoint

At [1c32cdee](https://github.com/david-arruga/atl-lean-formalization/tree/1c32cdee27de054126b97141997eb97bdf9eaf91), [numbering](docs/claim-numbering.md) preserves every formula by alternating bisimulation. MC-007 has a fixed-query word map and exact sizes. The space bound on a transducer remains open. See the [execution notes](ARCHITECTURE.md#executable-checks-on-the-numbered-game) for two implementation changes to the reference checker and input reader.

Lean 4.33.1 completed 140 clean build jobs with 13 existing linter warnings. Audit.lean passed 621 distinct axiom queries, four type queries and the new regression cases. A separate public import checked the numbering laws and theorem names. Replay matched 138 modules including the root and nine examples. The [environment scan](docs/audit-2026-12-13.md#whole-environment-scan) with the three extra example imports in the co-strategy record covered 5,757 constants from 137 modules below the root. No project axioms or dependencies beyond the standard three were found.

The audit checks acceptance and rejection through the binary reader and evaluator for H = 0. For the H = 1 case in [the example](docs/claim-numbering.md#exact-counts), an independent Python enumeration regenerated every bit using the block offsets and the stationary machine's center-cell rule. All 320,527 bits agreed. The 6,144 two-state X, G and U comparisons from the pointed game checkpoint also passed after the evaluator changes.

## Reachability game checkpoint

At [37deabf8](https://github.com/david-arruga/atl-lean-formalization/tree/37deabf8ca1f58524aad77752867eccc781ddcb9), [the fixed reachability query](docs/machine-choice.md#verified-semantic-reduction) expresses acceptance on the two-player claim game for each language in P. MC-007 is partial. Explicit numbering, transport to the binary model-checking language and a log-space writer remain open.

Lean 4.33.1 completed 136 clean build jobs with 13 existing linter warnings. Audit.lean passed 607 distinct axiom queries, four type queries and the game regressions. A standalone import checked all 19 new public theorems and repeated the tests. Replay matched 134 modules including the root and nine examples. The [environment scan](docs/audit-2026-12-13.md#whole-environment-scan) with the three extra example imports in the co-strategy record covered 5,613 constants from 133 modules below the root. No project axioms or dependencies beyond the standard three were found.

A separate bottom-up evaluation compared 16,416 claim answers and 66 root answers with direct machine execution. For H from 0 through 2 it covered every word of length at most H and six two-state machines. Each machine made one move, then halted with one of two answers. The test varied all three motions, replacing blank with 1 and either input bit with blank. The evaluator searched triples and checked all three challenges. All comparisons agreed.

## Circular simulation checkpoint

At [6b517b92](https://github.com/david-arruga/atl-lean-formalization/tree/6b517b921257c549002670db19e87f25d53d0be1), [bounded simulation](docs/machine-choice.md#verified-finite-boundary) covers all cells through H, preserves the unique head and transfers both decision outcomes. The width is 4(H+1) for inputs of length at most H. [Clock](ATL/Complexity/Clock.lean) supplies the two deadline choices. This completes the planned cell interface. The actual reductions and costs in MC-007 and SAT-011 remain open.

Lean 4.33.1 completed 134 clean build jobs with 13 existing linter warnings. Audit.lean passed 588 distinct axiom queries, four type queries and the circular tests. A standalone import checked the 28 public theorems and repeated the tests. Replay matched 132 modules including the root and nine examples. The [environment scan](docs/audit-2026-12-13.md#whole-environment-scan) with the three extra example imports in the co-strategy record covered 5,436 constants from 131 modules below the root. No project axioms or dependencies beyond the standard three were found.

The audit includes wraparound in both directions, a blank input at time zero, a halted control and a walk beyond the guarantee. A separate diagnostic compared 80,616 cells over horizons 0 through 5, all words of length at most H, every time through H and every address. Six machine variants wrote a work mark on the first step, moved left, right or stayed, then either halted after the second step or continued. Subsequent true input bits selected a left move. All comparisons with the integer execution agreed.

## Local computation checkpoint

At [8e46bfb0](https://github.com/david-arruga/atl-lean-formalization/tree/8e46bfb0b21281aba8687b583771e6232901ca60), [local simulation](docs/machine-choice.md#verified-integer-tape) preserves a unique head and the complete row at every time. Backward claims determine a unique value at each integer position. At a sufficient deadline, an accepting report is equivalent to membership and a rejecting report to nonmembership. This advances the cell interface outside the catalogue. The finite boundary and the reductions for MC-007 and SAT-011 remain open.

Lean 4.33.1 completed 131 clean build jobs with 13 existing linter warnings. Audit.lean passed 560 distinct axiom queries, four type queries and the regression cases. A standalone import of ATL checked all 17 new public theorems and repeated the cases. Replay matched 129 modules including the root and nine examples. The [environment scan](docs/audit-2026-12-13.md#whole-environment-scan) with the three extra example imports in the co-strategy record covered 5,328 constants from 128 modules below the root. No project axioms or dependencies beyond `propext`, `Quot.sound` and `Classical.choice` were found.

A separate finite diagnostic compared the center cell after one local step with that after one machine tick. It varied all 64 triples over the blank, two bits and one work symbol, five head locations from −2 to 2, three controls (running, accepting, rejecting), three directions, four writes and three target controls. Each test used a constant instruction table. All 34,560 cases agreed. The Lean proof quantifies over arbitrary transition tables.

## Machine checkpoint

At [5df2dd70](https://github.com/david-arruga/atl-lean-formalization/tree/5df2dd7023f08d07cb3c9bc8be2134d41b6dd1f8), [deterministic time](docs/machine-choice.md#common-machine-interface) covers all binary words. Observation at a deadline is equivalent to first halting by that deadline. Flipping the final controls preserves the configuration trace and gives complement closure for DTime, P and EXPTIME. SAT-024 remains partial. Polynomial-time writing, composition and SAT-013 are still required.

Lean 4.33.1 completed 129 clean build jobs with 13 existing linter warnings. Audit.lean passed 543 distinct axiom queries, four type queries and the machine examples. A standalone import of ATL checked all 29 new theorem names and repeated the examples. Kernel replay matched all 127 modules including the root and nine examples. The [environment scan](docs/audit-2026-12-13.md#whole-environment-scan) with the three extra example imports in the co-strategy record covered 5,223 constants in the 126 modules below the root. No project axioms or dependencies beyond `propext`, `Quot.sound` and `Classical.choice` were found.

## Pointed game checkpoint

At [58661e9f](https://github.com/david-arruga/atl-lean-formalization/tree/58661e9fc510fbe14da79230c7a8591bc020e7ce), [explicit games](docs/binary-games.md) have exact prefix and standalone decoding, a preflight capacity test, profile coverage and order, exact size and semantic model checking on all words. The public predecessor enumeration and its membership proof retain their original definitions. MC-006 and MC-008 remain partial.

Lean 4.33.1 completed 127 clean build jobs with 13 pre-existing linter warnings. Audit.lean passed 514 distinct axiom queries, four type queries and the regression cases. A separate public import checked the 25 new encoding theorems queried there. Kernel replay covered all 125 modules including the root and nine examples. The [environment scan](docs/audit-2026-12-13.md#whole-environment-scan) with the three additional imports below covered 5,020 constants in 124 modules below the root. No project axioms or dependencies beyond `propext`, `Quot.sound` and `Classical.choice` were found.

An independent finite diagnostic generated the 256 deterministic tables on two states with two binary choices per state. It wrote inputs directly, with p true only at state 1. For each of four coalitions and both roots, let T be the singleton target and P its one-step coalition predecessor. Compare X p with P, G p with the intersection of T and P, and (¬p) U p with their union. These simplifications use the two-state setting. All 6,144 words parsed and agreed. This diagnostic supplements the universal Lean theorems.

## Binary formula checkpoint

[Binary formula inputs](docs/binary-formulas.md) describes the canonical parser, exact size, decision problems and signature transformations. It includes a comparison of the reader with independent syntax counts on all 524,287 words of length at most 18. The general round trips are Lean theorems. The semantic interpretation of a parsed formula uses the existing typed decoder.

At [e26aba0](https://github.com/david-arruga/atl-lean-formalization/tree/e26aba0ad00642ff5d4d63a3de9eaf3ceea61543), Lean 4.33.1 completed 124 clean build jobs. The 13 linter warnings were in ten unchanged files. All 489 distinct axiom queries and four type queries in Audit.lean succeeded. A separate file importing only ATL checked all 67 new public theorems and the new regression cases. Kernel replay covered 122 compiled modules including the root and nine examples. The environment scan inspected 4,812 constants from all 121 modules below the root. It found no project axiom declarations or transitive dependencies beyond `propext`, `Classical.choice` and `Quot.sound`.

Use the [reproduction commands](docs/audit-2026-12-13.md#reproduction) at this revision and the same additional example imports as in the [co-strategy checkpoint](#co-strategy-checkpoint).

## Co-strategy checkpoint

The [comparison](docs/co-strategies.md) connects both selector presentations to the same state paths. On arbitrary games, negated G and U admit co-strategy witnesses and extremal fixed-point descriptions. On image-finite games, positional and perfect-recall truth agree for all original formulas. Tests cover merged successors, a goal at time zero, an infinite choice of delays and incompatible witnesses for two guarantees.

At [0298cdd](https://github.com/david-arruga/atl-lean-formalization/tree/0298cddc0b26616c6adbd62862629dc097239c7a), Lean 4.33.1 completed 117 clean build jobs. The 13 linter warnings were in ten unchanged files. All 422 distinct axiom queries and four type queries in Audit.lean passed. A standalone file importing only ATL checked the 34 new public library theorems and the time-zero regression. Kernel replay covered all 115 compiled modules, including nine examples and the root. The environment scan inspected 4,398 constants in the 114 modules below the root. There were no project axiom declarations. Transitive axiom dependencies were confined to `propext`, `Classical.choice` and `Quot.sound`.

Use the [reproduction commands](docs/audit-2026-12-13.md#reproduction) at the pinned revision. For the [whole environment scan](docs/audit-2026-12-13.md#whole-environment-scan) add imports of `ATL.Examples.PlayerSupport`, `ATL.Examples.InfiniteBranching` and `ATL.Examples.SafetyWitnesses` to the historical import list.

## Agreement and support checkpoint

[Agreement and player support](docs/player-support.md) traces the formal statements, the zero-player boundary, the separating game and the executable general decision. The decision procedures agree on all positive signatures. Grouping outside moves preserves the entire state-path objective for coalitions of whole groups.

At [cee3373](https://github.com/david-arruga/atl-lean-formalization/tree/cee3373f430f4b48aaaead7e302eb6465a5b5cdf), Lean 4.33.1 completed a clean build of 112 jobs. The 13 linter warnings were in ten unchanged files. All 382 distinct axiom queries and four type queries in Audit.lean succeeded. Kernel replay covered exactly 110 modules, including the import root and seven examples. The full environment scan found 4,284 constants in the 109 modules below the root, including private and generated declarations. None was an axiom declaration. Every dependency list was a subset of `propext`, `Classical.choice` and `Quot.sound`.

Use the [reproduction commands](docs/audit-2026-12-13.md#reproduction) at this revision. For the [whole environment scan](docs/audit-2026-12-13.md#whole-environment-scan), add `import ATL.Examples.PlayerSupport` to the historical import list. The [README example](README.md#which-players-can-the-model-use) returned `(false, true)` with only the public import.

## Findings from the fourth pass

- [Effectivity](docs/effectivity.md) traces the original argument to Pauly's dissertation and the correction in GJT13. Exact representation on infinite outcome sets needs true playability. The abstract soundness argument uses empty-coalition invariants and finite completeness to compare validities. It leaves the existing Lean completeness statement unchanged.
- [Upper bounds](docs/satisfiability-upper-bounds.md) distinguishes the fixed-signature automata theorem from uniform type elimination. SAT-029 gives a paper bound on total matching calls for explicit coalition masks. SAT-009 still needs an encoded time proof.
- [Machine reductions](docs/machine-reductions.md) identifies a concrete theorem for the stack-to-tape P comparison and an external machine-to-circuit compiler. MC-013 and SAT-031 are candidate alternatives to the [alternating-machine routes](docs/reduction-sources.md). Their ATL reductions and costs remain unverified in Lean.
- [Finite checks](docs/fourth-review-checks.md) cover all two-state, two-player playable frames for the induction schemes and a restricted family of addressed circuits. A cyclic control distinguishes least circuit truth from mere local support.

## Decisions carried forward

- Keep the original grammar and [explicit CGS baseline](docs/model-representations.md). Maintain the distinctions between coalition matching, model coverage and satisfaction at a point.
- Preserve the [image-finite scope](docs/co-strategies.md) of the natural-number rank proof. Exact representation and equality of validities require different hypotheses.
- Keep the [restricted fragment arguments](docs/fragment-reductions.md) separate from the main upper bounds. The single-variable hardness route does not require the full block translation.
- Continue to separate semantic correctness, event counts, cost on words and the fine O(mℓ) implementation target. The complexity libraries remain external candidates. No change of Lean toolchain or dependencies has been made.

## Decisions after the four reviews

- The [agreement contract](docs/implementation-contracts.md) specializes the generic semantics to positive signatures and records the zero-player exception. The formula word languages separate invalid input from semantic rejection. Empty support has different consequences for tight and general satisfiability.
- The [model-checking plan](docs/model-checking-plan.md) charges table preparation, proposal numbering, arena construction, worklists and complete formula evaluation. An indexed operation bound and polynomial membership on binary words need separate proofs.
- The [machine comparison](docs/machine-choice.md) selects a direct local computation argument for both hardness results. The circuit and alternating-graph approaches remain documented. The external source scan does not establish transitive axiom dependencies. No external code has been incorporated.
- [Reproducible tests](docs/synthesis-checks.md) compare projected ranks, address updates, cell assertions and bounded tape computations. The [README](README.md) is now in English.

## Next Lean checkpoint

Handle state 4, the second claim. Prove that its proposed cell at address zero is blank with control zero. It matches precisely for empty input and start control zero. Use a bounded input test and restore the cursor before dispatching to the repeated index writer. Preserve the bank and peak, and identify the remaining suffix. The rest of the table and formula linkage remain open.

Access to the original FOCS text and the cited Coq archive remains unresolved. The owner's choice of repository license is also pending.
