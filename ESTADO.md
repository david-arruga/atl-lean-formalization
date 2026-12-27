# ATL Lean Formalization · Project checkpoint

## Start here · 27 December 2026

**Phase I · ATL27-08 closed.** 27 December 2026 · [Results](docs/atl27-08.md) · [Verification](sessions/20261227T181856-1649774a.md) · 118 IDs, 5 definitions, 107 proved, 3 partial and 3 open. [Monitor](sessions/README.md) · [Next block](#next-block)

**Verified inputs.** [1eb723fa](https://github.com/david-arruga/atl-lean-formalization/commit/1eb723fa3e977c233f3d66565d66285eacb4b414) · Lean 4.33.1 · 86,925 roots · 93,583 declarations visited · 13,721 matched axiom reports · 3,099 replayed modules. Only `propext`, `Classical.choice` and `Quot.sound` occurred. [Command records](sessions/20261227T181856-1649774a.json). No pending recovery.

**SAT-022 · Proved.** [The original writer](ATL/Complexity/MarkerComplete.lean) is a single polynomial reduction. [Literal syntax](ATL/Complexity/LiteralComplete.lean) and [binary variable names](ATL/Complexity/SparseComplete.lean) give EXPTIME-completeness with at most one or exactly one distinct variable for every fixed positive signature. [The menu comparison](ATL/Satisfiability/SingleMenus.lean) permits arbitrary common action sets and nonempty menus.

**SAT-023 · Proved.** [One table](ATL/Complexity/SparseRuns.lean) translates arbitrary original formulas in the same sparse representation. It preserves satisfiability in both directions and the [ordered nonempty coalitions](ATL/Complexity/SparseMasks.lean) with the X repetitions required by the block width. Its semantic witnesses may change. The [guard obstruction](ATL/Satisfiability/SingleGuard.lean) concerns a different construction.

**Scope.** The review retains classical ATL, the fixed nonempty signature and the existing cost model. No reserve route was activated. The three partial comparisons retain their qualifications.

### Previous baseline · ATL27-07

**Phase I · ATL27-07 closed.** [Results](docs/atl27-07.md) · [Verification](sessions/20261227T171938-7536cde5.md) · 118 IDs, 5 definitions, 107 proved, 3 partial and 3 open. [Monitor](sessions/README.md) · [Next block](#next-block)

**Verified inputs.** [0da5c197](https://github.com/david-arruga/atl-lean-formalization/commit/0da5c197d10c0639a6ad748b01f35a5289af828b) · Lean 4.33.1 · 86,118 roots · 92,733 declarations visited · 13,499 matched axiom reports · 3,057 replayed modules. Only `propext`, `Classical.choice` and `Quot.sound` occurred. [Command records](sessions/20261227T171938-7536cde5.json). All 18 candidate paths from 4c5b47ac are on main. No pending recovery.

**SAT-022 · Proved.** [Single.complete](ATL/Complexity/MarkerComplete.lean) gives EXPTIME-completeness on binary words with exactly one declared letter for every fixed positive signature. [StackPort.target](ATL/Complexity/PortTarget.lean) provides the missing physical input. One timed transducer supplies the output and both headers in Single.singleRun. [decodedRun](ATL/Complexity/BlockEndpoint.lean) recovers a tree with empty player support even on no-instances.

**SAT-023 · Proved.** [BlockWriter.embedding](ATL/Complexity/BlockEndpoint.lean) handles arbitrary original ATL, retaining the player signature and support. [Plan menus](ATL/Satisfiability/BlockMenus.lean), [fixed-point transfer](ATL/Satisfiability/BlockWindow.lean) and [both directions](ATL/Satisfiability/BlockEquivalence.lean) justify the model change. [Primitive input](ATL/Complexity/BlockPrimitiveReduction.lean) includes falsity and implication, even with no source variables.

**Scope.** Classical ATL only. The three qualified comparisons and three reserve routes retain their admission criteria. No change to the player convention or the cost model.

### Previous baseline · ATL27-06

**Phase I · ATL27-06 closed.** [Results](docs/atl27-06.md) · [Verification](sessions/20261227T132340-48b82c50.md) · [Monitor](sessions/README.md) · [Next block](#next-block)

**Verified inputs.** [6dd00100](https://github.com/david-arruga/atl-lean-formalization/commit/6dd00100ced94f9f45130e7c02a759ebef66a41a) · Lean 4.33.1 · 85,371 roots · 91,981 declarations visited · 13,342 matched axiom reports · 3,023 replayed modules. Only `propext`, `Classical.choice` and `Quot.sound` occurred. [Command records](sessions/20261227T132340-48b82c50.json). All proof inputs are on main. The last publication after this revision only updates records and documentation.

**SAT-026 and SAT-021 · Proved.** [Tight flat X](ATL/Complexity/FlatComplete.lean), [flat original ATL and the paper’s X,U,R fragment](ATL/Complexity/FlatFragments.lean) are Σ₃ᴾ-complete on binary words. The positive player count varies. [Finite witnesses](ATL/Complexity/FlatFinite.lean) use deterministic continuations and a final absorbing row. The original and marked binary readings are separate languages.

**SAT-027 · Proved.** [A timed one-letter reduction](ATL/Complexity/MarkerTimed.lean) preserves finite serial AX/AG satisfiability in both directions. **SAT-022 · Partial.** [Fixed-player membership](ATL/Complexity/MarkerDecision.lean) and [three timed stages with a polynomial total](ATL/Complexity/MarkerStages.lean) are proved. The remaining obligation is a single writer in the reduction model. Start with [Marker.Single.SourcePort](ATL/Complexity/MarkerSourcePort.lean).

**Inventory.** [Current scope](ROADMAP.md#core-checkpoint) · 118 IDs, 5 definitions, 105 proved, 4 partial and 4 open. Classical ATL only. MC-010 remains settled on ordered guards, including the distinction between the two-block predecessor and adaptive third-level model checking. Keep the REP-004, REP-005 and SAT-020 qualifications, both thesis projects and the deferred EQ-006 investigation separate.

### Previous baseline · ATL27-05

**Phase I · ATL27-05 closed.** [Results](docs/atl27-05.md) · [Verification](sessions/20261227T122158-2838efa6.md) · [Monitor](sessions/README.md) · [Next block](#next-block)

**Verified inputs.** [188bf9b7](https://github.com/david-arruga/atl-lean-formalization/commit/188bf9b75c5f521c2884240087959f2b92fdc273) · Lean 4.33.1 · 84,286 roots · 90,796 declarations visited · 13,039 matched axiom reports · 2,922 replayed modules. Only `propext`, `Classical.choice` and `Quot.sound` occurred. [Command records](sessions/20261227T122158-2838efa6.json). This revision includes all 19 paths from the previous recovery line. No separate candidate remains from ATL27-05.

**MC-010 · Proved for ordered guards.** Total [one-step membership and hardness](ATL/Complexity/ImplicitComplete.lean) give Σ₂ᴾ-completeness. [The two total model-checking languages](ATL/Complexity/ImplicitChallengeComplete.lean) are Δ₃ᴾ-complete under ordinary timed reductions. The positive, numbered menus permit syntactically valid tests against unavailable actions. Keep original ATL and the separate Release reading distinct.

**SAT-026 · Partial.** [Flat.package](ATL/Satisfiability/FlatBoundary.lean) gives the tight flat X reduction, complete player support, the positive-signature boundary and an exact node count. The [semantic source](ATL/Satisfiability/FlatThree.lean) has three explicit Boolean blocks. The physical reduction and the upper bounds remain open.

**Inventory.** [Current scope](ROADMAP.md#core-checkpoint) · 118 IDs, 5 definitions, 102 proved, 4 partial and 7 open. Classical ATL only. The qualifications on REP-004, REP-005 and SAT-020 are unchanged. Keep both thesis projects and the deferred EQ-006 investigation separate.

### Previous baseline · ATL27-04

**Phase I · ATL27-04 closed.** [Results](docs/atl27-04.md) · [Verification](sessions/20261227T040133-40c48f2b.md) · [Monitor](sessions/README.md) · [Next block](#next-block)

**Verified inputs.** [ff96fd21](https://github.com/david-arruga/atl-lean-formalization/commit/ff96fd2198642478e549941bba877d55433d8a2c) · Lean 4.33.1 · 82,849 roots · 89,317 declarations visited · 12,735 matched axiom reports · 2,830 replayed modules. Only `propext`, `Classical.choice` and `Quot.sound` occurred. [Command records](sessions/20261227T040133-40c48f2b.json). Includes the entire ATL27-03 recovery branch. Excludes the [MC-010 recovery branch](https://github.com/david-arruga/atl-lean-formalization/tree/8007cf677898cf8a67dd982e36fb327687746f4a).

**MC-011 · Proved within the stated scope.** [Valid one-step inputs](ATL/Complexity/ATSPromiseNP.lean) have an NP-complete extension. Both [original](ATL/Complexity/ATSCellComplete.lean) and [Release](ATL/Complexity/ATSWideComplete.lean) conventions give Δ₂ᴾ-complete total model checking. Keep the promised predecessor separate from total `Pre`. The latter's NP upper bound has never been assumed.

**MC-010 · Partial.** [Two quantified blocks](ATL/Complexity/ImplicitBounded.lean), [ordered tests and a local VM bound](ATL/Complexity/ImplicitComparison.lean), [the binary map](ATL/Complexity/ImplicitLanguage.lean) and [its length](ATL/Complexity/ImplicitLength.lean) are checked. The guarded binary codec includes unary action constants, a mandatory default and an exact end-of-input check.

**Inventory.** [Current scope](ROADMAP.md#core-checkpoint) · 118 IDs, 5 definitions, 101 proved, 4 partial and 8 open. The scope remains classical ATL. Keep the REP-004, REP-005 and SAT-020 qualifications. The thesis projects and the deferred EQ-006 investigation are separate.

### Previous baseline · ATL27-03

**Phase I · ATL27-03 closed.** [Results](docs/atl27-03.md) · [Verification](sessions/20261227T025737-18a05482.md) · [Monitor](sessions/README.md) · [ATL27-04](#next-block)

**Verified inputs.** [e05caed8](https://github.com/david-arruga/atl-lean-formalization/commit/e05caed81cbbb0befa4e929af12a26cfe03bef66) · Lean 4.33.1 · 81,277 roots · 87,722 declarations visited · 12,401 matched axiom reports · 2,751 replayed modules. Only `propext`, `Classical.choice` and `Quot.sound` occurred. [Command records](sessions/20261227T025737-18a05482.json). Includes the full ATL27-02 flag candidate. Excludes the [ATL27-03 recovery branch](https://github.com/david-arruga/atl-lean-formalization/tree/88db89959afdc9f3009f7039afa45a1c33c1f21f).

**MC-011 · Partial.** Both flag producers are proved. The ordinary timed reductions establish [NP-hardness for predecessor and Δ₂ᴾ-hardness for listed model checking](ATL/Complexity/ATSFlagHardness.lean), preserving the target promises on every word. Main also contains the [deadline](ATL/Complexity/ATSPromiseDeadline.lean) and [input prefix](ATL/Complexity/ATSPromiseFrame.lean). The recovery branch has the promised NP upper bound and a separate NP test for invalidity on parsed sources. Full physical membership for listed formulas is open.

**Inventory.** [Current scope](ROADMAP.md#core-checkpoint) · 118 IDs, 5 definitions, 100 proved, 4 partial and 9 open. The scope remains classical ATL. Keep the REP-004, REP-005 and SAT-020 qualifications. The thesis projects and the deferred EQ-006 investigation are separate.

### Previous baseline · ATL27-02

**Phase I · ATL27-02.** [Results](docs/atl27-02.md) · [Verification](sessions/20261227T003918-6fd76fbe.md) · [Monitor](sessions/README.md) · [Next block](#next-block)

**Verified inputs.** [06b8a2e9](https://github.com/david-arruga/atl-lean-formalization/commit/06b8a2e970eda4ab3d2ec3a992656b1eb00d0a05) · Lean 4.33.1 · 79,533 roots · 85,974 declarations visited · 12,062 matched axiom reports · 2,678 replayed modules. Only `propext`, `Classical.choice` and `Quot.sound` occurred. [Command records](sessions/20261227T003918-6fd76fbe.json). These totals include the entire previous oracle tape candidate. They exclude the [new flag stream candidate](sessions/20261227T003918-6fd76fbe.md#follow-up-candidate).

**MC-011 · Partial.** For every fixed oracle table and exponent, [the SAT reply verifier](ATL/Complexity/ATSReplayDecider.lean) is an ordinary one-tape decider with first halt by $7565(N+1)^4$ on arbitrary binary packets. [The class equivalence](ATL/Complexity/ATSAdaptiveEquivalence.lean) proves both directions between polynomial adaptive computation with a fixed NP oracle and sequential verification. The indexed reduction now covers the entire defined source class. The physical reductions need [one stream for each writer](ATL/Complexity/ATSRetainedTargets.lean). Physical ATS membership remains open.

**Inventory.** [Current scope](ROADMAP.md#core-checkpoint) · 118 IDs, 5 definitions, 100 proved, 4 partial and 9 open. Continue MC-011 first. The classical ATL scope, REP-004, REP-005 and SAT-020 qualifications are unchanged. Keep both thesis projects and the deferred EQ-006 investigation separate.

### Previous baseline · ATL27-01

**Phase I · ATL27-01.** [Binary ATS decisions](docs/atl27-01.md) · [Verification record](sessions/20261226T231518-8d20de40.md) · [Monitor](sessions/README.md) · [Next block](#next-block)

**Verified inputs.** [75cecff2](https://github.com/david-arruga/atl-lean-formalization/commit/75cecff27ffed1b8823a8e0f3aec65b824e8923a) · Lean 4.33.1 · 73,722 roots · 80,138 declarations visited · 11,358 matched axiom reports · 2,506 replayed modules. Only propext, Classical.choice and Quot.sound appeared. [Recorded commands](sessions/20261226T231518-8d20de40.json). These figures exclude the new [oracle tape candidate](sessions/20261226T231518-8d20de40.md#oracle-tape-candidate). The earlier numbered candidate is integrated.

**MC-011 · Partial.** For valid one-step inputs the certificate is at most the length of the binary input and verification has quadratic indexed work. The direct 3SAT writer has a cubic clock and emits the exact numbered word. The full decision algorithm agrees with the existing compiler, including both failure modes. It uses at most $N+N^3$ adaptive SAT queries and $768(N+1)^4$ indexed work outside the oracle. Lower bounds cover bounded verifier projections, sequential SAT and a controller with a uniform prefix verifier. Physical machine implementations remain open.

**Inventory.** [118 IDs](ROADMAP.md#core-checkpoint), 5 definitions, 100 proved, 4 partial and 9 open. The scope remains classical ATL. Continue MC-011 first. REP-004, REP-005 and SAT-020 retain their qualifications. No thesis work or deferred EQ-006 investigation is part of this block.

### Previous baseline · ATL26-03

**Phase I · ATL26-03.** [Guarded translations](docs/atl26-03.md) · [ATS predecessors](docs/ats-predecessors.md) · [Verification record](sessions/20261226T215514-5ea62b46.md) · [Monitor](sessions/README.md) · [Next block](#next-block)

**Verified inputs.** [c9a06f52](https://github.com/david-arruga/atl-lean-formalization/commit/c9a06f5246131b06515a4eebcc9a6835ec4d729d) · Lean 4.33.1 · 70,150 roots · 76,544 declarations visited · 10,598 matched axiom reports · 2,359 replayed modules. Only propext, Classical.choice and Quot.sound appeared. [Recorded commands](sessions/20261226T215514-5ea62b46.json). The original classical ATL scope is unchanged. The thesis repositories and the deferred AHKV98 question are outside this run.

**REP-005 · Partial.** The packed input has passed the full checks. For implicit size $S$ counting states and guard nodes, the optimal worst-case number of explicit entries is one at $S=2,3$ and $2^{S-4}+1$ thereafter. In the reverse direction with variable player count, unit profile prices require order $m\log m$ for guard trees. Coordinate pricing permits a linear clock. [Sparse names and literal output](docs/atl26-03.md#how-the-legal-names-are-read) require their own input conventions. Reopen for a precise comparison with the source tariff.

**MC-011 · Partial.** A valid two-state ATS distinguishes raw inclusion from actual successors. [Corrected test](docs/ats-predecessors.md#the-exact-repair), bounded binary certificates and cubic indexed verification on reduced valid inputs. The reduction from three-literal clauses preserves satisfiability at the root and has polynomial named storage. The next block carries it to the numbered representation.

**Inventory.** [118 IDs](ROADMAP.md#core-checkpoint), 5 definitions, 100 proved, 4 partial and 9 open. MC-011 moves from open to partial. REP-004, REP-005 and SAT-020 retain their qualifications.

### Previous baseline · ATL26-02

**Phase I · ATL26-02.** [Scientific notes](docs/atl26-02.md) · [Verification record](sessions/20261226T203250-a838ebbe.md) · [Monitor](sessions/README.md) · [Next block](#next-block)

**Final verification.** [bc79cbfb](https://github.com/david-arruga/atl-lean-formalization/commit/bc79cbfbb83c777a81e3fb505969952211122778) · Lean 4.33.1 · 68,650 roots · 75,031 visited declarations · 10,268 axiom reports with exact multiplicities · 2,303 modules replayed. Only propext, Classical.choice and Quot.sound appeared. [Monitored evidence](sessions/20261226T203250-a838ebbe.json). The original classical ATL scope is unchanged. No thesis changes. AHKV98 remains deferred.

**SAT-030 · Proved.** [Indexed clock](ATL/Satisfiability/TreeTime.lean) for the original Büchi machine and the same concurrent satisfiability answer. The exponent is polynomial in formula size for each fixed positive player count. The typed input and word-operation convention are essential.

**MC-009 · Proved.** [Nonuniform AC⁰](ATL/Complexity/CPreLanguage.lean) for one explicit predecessor row with common local arity at least two. The dimensions are supplied per length or tagged. [Two valid readings](ATL/Complexity/CPreAmbiguity.lean) of `10011000` have opposite answers.

**REP-005 · Partial.** [Keyed explicit input](ATL/Encoding/GuardedKeyGame.lean) gives linear time. [Reduced listed ATS input](ATL/Encoding/GuardedChoicesGame.lean) gives quadratic time. [Normalized guarded input](ATL/Encoding/GuardedTranslation.lean) gives single-exponential explicit and shared ATS output with charged dimensions. [Cube.no_uniform_linear](ATL/Encoding/GuardedSeparation.lean) rules out a uniform linear guard-tree bound with variable signatures and unit pricing of full entries, even if the target game changes. [Literal ATS output](ATL/Encoding/GuardedBoundary.lean) also needs a signature qualification.

**Inventory.** [118 IDs](ROADMAP.md#core-checkpoint), 5 definitions, 100 proved, 3 partial and 10 open. REP-004 remains partial under R24-02. SAT-020 keeps the literal counterexample and separate prepared-input variant.

### Previous baseline · ATL26-01

**Phase I · ATL26-01.** [Scientific notes](docs/atl26-01.md) · [Verification record](sessions/20261226T191529-fefa539d.md) · [Monitor](sessions/README.md) · [Next block](#next-block)

**Final verification.** [41a8ff81](https://github.com/david-arruga/atl-lean-formalization/commit/41a8ff814b7fa5ac1033ead41921f9494f46de8b) · Lean 4.33.1 · 66,562 roots · 72,892 visited declarations · 9,837 axiom reports with exact multiplicities · 2,248 modules replayed exactly once. Only propext, Classical.choice and Quot.sound appeared. [Monitored evidence](sessions/20261226T191529-fefa539d.json).

**SAT-020 · Partial.** Recovered the scientific delta of 1a64f70a. [Terminal marking](ATL/Satisfiability/HintikkaFixed.lean) for an occurrence is equivalent to finite realization. [Elimination](ATL/Satisfiability/HintikkaSweep.lean) terminates and yields a [finite positional model](ATL/Satisfiability/HintikkaFiniteRun.lean) from an open tableau. Use the empty-coalition dual for the unindexed grand negative and run E2 even without events. [Omission of the grand test](ATL/Satisfiability/HintikkaGrand.lean) admits a false positive. Keep this explicit convention distinct from the printed indexing rule.

**Literal SR still loses a satisfiable seed.** [The obstruction](docs/atl25-02.md#minimality-and-eventuality-realization) survives the complete sweeps. [Prepared inputs](ATL/Satisfiability/HintikkaPrepared.lean) give a separate equivalence, [exact support](ATL/Satisfiability/HintikkaTight.lean) and a [linear exponent](ATL/Satisfiability/HintikkaEconomy.lean). Preprocessing changes the input, preserving truth and player support.

**SAT-030 · Partial.** [Pair game](ATL/Satisfiability/TreePlan.lean) · [Boolean search](ATL/Satisfiability/TreeProjection.lean) · [Logical charge](ATL/Satisfiability/TreeCharges.lean). The implementation clock remains incomplete. [Inventory](ROADMAP.md#core-checkpoint) with 118 IDs, 5 definitions, 98 proved, 3 partial and 12 open. REP-004 stays under R24-02. AHKV98 remains deferred.

### Previous baseline · 25 December 2026

**Phase I · ATL25-02.** [Scientific notes](docs/atl25-02.md) · [Run record](sessions/20261225T194444-a91fbe73.md) · [Monitored checks](sessions/20261225T194444-a91fbe73.json) · [Next block](#next-block)

**Verified on main.** [7455d5f9](https://github.com/david-arruga/atl-lean-formalization/commit/7455d5f91e4427dece0f6c36443279d5e66b461b) integrates the [four polynomial transfers](ATL/Complexity/SerialWriter.lean). [9c4ee9a3](https://github.com/david-arruga/atl-lean-formalization/commit/9c4ee9a3af61f6ce5b6847e1a83321326077d8c0) adds the [Hintikka truth comparison](ATL/Satisfiability/HintikkaTruth.lean) and [tableau tests](ATL/Satisfiability/HintikkaMarking.lean). Lean 4.33.1 · 65,160 roots · 71,460 visited declarations · 9,525 reports with exact multiplicities · 2,202 modules replayed exactly once. Only propext, Classical.choice and Quot.sound appeared.

| ID | Settled | Boundary |
|---|---|---|
| SAT-025 · Proved | All words from finite serial AX/AG to fixed positive, supplied, tight and general targets | The compiled writers bound first halt and space, including malformed inputs. |
| SAT-019 · Proved | Both model and structure conversions on the same frame and point | Partial labels. Positive U and failed G use different witnesses. |
| SAT-020 · Partial | SR, voting, a finite label bound and a satisfiable tight input lost by literal inclusion minimization | The state forced by θ already contains the continuation of u. Adding the true target breaks minimality. [Formal case](docs/atl25-02.md#minimality-and-eventuality-realization). |

**Candidate at that handoff, integrated in ATL26-01.** [1a64f70a](https://github.com/david-arruga/atl-lean-formalization/commit/1a64f70a573f58a84725600f94e79a53f6710aa9) contains the conditional positional extraction. [Recovery details](sessions/20261226T191529-fefa539d.md). The [independent checks](sessions/20261225T194444-a91fbe73.md#independent-checks-of-the-extraction-branch) include all 9,556 reports and 2,208 module replays. These files were outside the ATL25-02 monitored inputs.

**At the ATL25-02 handoff.** [118 entries](ROADMAP.md#core-checkpoint) with 5 definitions, 98 proved, 2 partial and 13 open. REP-004 remains partial under R24-02. AHKV98 remains deferred.

### Earlier checkpoint · ATL25-01

**Phase I · ATL25-01.** [Proof notes](docs/atl25-01.md) · [Session evidence](sessions/20261225T183835-df352927.md) · [Verifier](sessions/20261225T183835-df352927.json)

**Verified inputs at [43a90afe](https://github.com/david-arruga/atl-lean-formalization/commit/43a90afeb230f753efb43ba5d048319024d6a97c).** Lean 4.33.1 · 63,695 roots and 69,981 visited declarations · 9,315 axiom reports with exact multiplicities · 2,167 modules replayed exactly once. Only propext, Classical.choice and Quot.sound appeared. The three semantic comparisons also passed a clean build together. The [integration checks](checks/ATL25Comparisons.lean) keep the same tree, signature and valuation in the two game polarities and preserve faithful assignments in the general Moore comparison.

| ID | Settled claim | Boundary |
|---|---|---|
| REP-006 | [Moore satisfiability](ATL/Model/MooreSatisfiability.lean) for fixed and existentially chosen signatures | Positive finite menus by state and player. Infinite local state spaces allowed. |
| FP-014 | [Finitely bounded game](ATL/Model/FiniteEvaluation.lean) agrees with positional truth in both roles | Image-finite common fragment. G is false release. |
| SAT-012 | [Tree language and nonemptiness](ATL/Satisfiability/TreeAlphabet.lean) | All positive menu sizes for language equality. Sufficient degree for satisfiability. |
| SAT-029 | [Shared matching execution](ATL/Complexity/SATMatchingExecution.lean) | At most 2^(7B) candidate/profile calls. No bit-time claim for an individual test. |

**At the ATL25-01 handoff.** The inventory had 5 definitions, 96 proved, 2 partial and 15 open. SAT-025 was next. REP-004 remains partial under the R24-02 pricing decision. AHKV98 remains deferred.

### Previous baseline · 24 December 2026

**Phase I · ATL-R24-02 after block 1859 · REP-004 remains partial.** The [presentation tests](docs/rep004-cost-tests.md) characterize when each existing literal clock meets its bound. The [first verification](sessions/20261224T134310-585dad4c.md#literal-translator-verification) passed on [088c8fa1](https://github.com/david-arruga/atl-lean-formalization/commit/088c8fa1a749c14072fc13be7636113168628248). The cost criteria reached main at [28c0053b](https://github.com/david-arruga/atl-lean-formalization/commit/28c0053b7c2b6d287c69f648813af1fcfd807380). The [Moore product](ATL/Model/Moore.lean) and both criteria were checked together on the inputs preserved at [3eab2c90](https://github.com/david-arruga/atl-lean-formalization/commit/3eab2c90c53abb158372eac67546984be1075a0a). [Combined verification](sessions/20261224T134310-585dad4c.md#combined-verification) · Lean 4.33.1 · 2,158 build jobs · 63,113 roots · 69,397 declarations · 9,232 audit reports · 2,156 distinct modules replayed. Only propext, Classical.choice and Quot.sound occurred. No promotion.

**R24-01.** The [acceptance matrix](docs/rep004-acceptance.md) settles the conditional comparisons. Bounded signatures give both degrees for serial, positive, numbered inputs with literal output. Variable signatures require justified pricing or domination. The [diagnostic](checks/Rep004Acceptance.lean) proves that distributed activity alone cannot buy cubic literal length in states plus profile entries. The catalogue and scope are unchanged.

**Compiler baseline.** The [direct compact compiler](ATL/Encoding/ArrivalCommonRadixCompilerComparison.lean) starts with a promised bare game and arbitrary suffix. The first halt returns the complete compact word and the untouched suffix. Both carriers are covered and the starts are related. See the [measure comparison](docs/rep004-correspondence.md) before interpreting the clock.

**Review verification.** [07905f22](https://github.com/david-arruga/atl-lean-formalization/commit/07905f22563194da47f47c62c3e91b4829017e2e) · [Session evidence](sessions/20261224T124700-ad1eb15d.md) · [Verifier record](sessions/20261224T124700-ad1eb15d.json). Lean 4.33.1 passed all four stages on 2e1acc54, with 9,223 matched reports and 2,154 exact replays. The new private diagnostic passed its own compile, dependency walk, four axiom queries and module replay.

**Block 1859 verification.** [e0d0fab9](https://github.com/david-arruga/atl-lean-formalization/commit/e0d0fab99ef5f001a2b12d0410976fb15ad1610e) recovers the 29 scientific paths from 7c512d5d after the [interrupted replay](sessions/20261224T040837-d8e653b4.md). Lean 4.33.1 passed 2,156 build jobs. The dependency walk checked 63,074 roots and visited 69,358 declarations. Only propext, Classical.choice and Quot.sound appeared. All 9,223 audit reports matched with multiplicity (9,221 distinct names). Kernel replay matched all 2,154 source modules exactly once. Stage durations were 2.323, 38.791, 331.862 and 367.115 seconds. See the [verification record](sessions/20261224T050912-7a424306.md).

**Scope.** The classical ATL conventions are unchanged. All three reuse candidates in the [fifth review](docs/coverage-review-5.md) are now checked without adding catalogue IDs. Quotients assume move stability and claim neither coarsest refinement nor minimality. The scheduled result counts carrier states only. The [inventory](ROADMAP.md#core-checkpoint) still has 21 partial or open IDs. The [priority review](docs/phase-one-priorities.md) recommends finishing the REP-006 class comparison next.

| Anchor | Revision or evidence |
|---|---|
| Last checked library baseline before the standalone diagnostic | [e0d0fab9](https://github.com/david-arruga/atl-lean-formalization/commit/e0d0fab99ef5f001a2b12d0410976fb15ad1610e) · Lean 4.33.1 |
| Scope at this checkpoint | [Mission](https://github.com/david-arruga/atl-lean-formalization/blob/cb591ece98d1ff2b071ede7fa3da6ada861eac2a/MISSION.md) · [Conventions](https://github.com/david-arruga/atl-lean-formalization/blob/cb591ece98d1ff2b071ede7fa3da6ada861eac2a/SCOPE.md) · [Current proof order](ROADMAP.md) |
| Rationale | [Research decisions](docs/research-decisions.md) · [Event bounds](docs/word-evaluation.md) · [Validation and indexing](docs/validation-machine.md) · [Reverse execution](docs/reverse-execution.md) · [Selection and readout](docs/atom-selection.md) · [Row indexing](docs/row-index.md) · [Physical predecessor](docs/predecessor-machine.md) · [Successor stream](docs/successor-stream.md) · [Staged predecessor](docs/staged-predecessor.md) · [Restoring query](docs/restoring-query.md) · [Region decision](docs/region-decision.md) · [P-completeness](docs/explicit-completeness.md) · [Sparse regions](docs/sparse-regions.md) · [Indexed graph programs](docs/indexed-graph.md) · [Direct writer](docs/direct-endpoints.md) · [Strategic X](docs/strategic-next.md) · [Temporal worklists](docs/strategic-worklist.md) · [Indexed writer](docs/indexed-writer.md) · [Menu preparation](docs/menu-preparation.md) · [Formula fetch](docs/formula-fetch.md) · [Flat labels](docs/label-addressing.md) · [Compiler stack](docs/compiler-stack.md) · [Indexed time](docs/ahk52.md) |
| Evidence | [Catalogue](THEOREM_CATALOGUE.md) · [Verification record](PROGRESS.md#direct-compact-compiler) · [Fifth review](docs/coverage-review-5.md) |

### What we are building

Build a reusable, independently checkable Lean 4 reference for the established mathematics of classical ATL. Cover syntax and semantics, strategic reasoning, equivalences, expressiveness, deduction, model existence, decisions and complexity. Keep the proofs, English explanations, primary references, counterexamples and reproduction instructions together here. Translate earlier Spanish notes incrementally. The two thesis projects (Path1 and Path2) are independent. Cite any specific comparison explicitly.

The [module audit](docs/audit-2026-12-13.md#findings) and four literature reviews support retaining the semantic core. Track claims by source, hypotheses, precise Lean statement and remaining gap. Revisit coverage as new sources or corrections appear. The catalogue is a working inventory. Completing it would still require a coverage review.

- **Reference semantics.** AHK02 original ATL on finite synchronous concurrent games with at least one player, nonempty local menus and a deterministic successor per joint move. Strategies are pure with perfect information and recall of state histories. Each modality binds its own strategy. Strong U requires one strategy for all outcomes, with a possibly different witness time on each. Time zero is allowed. The guard holds strictly before that time.
- **Language.** Atoms, negation, disjunction, strategic X, G and strong U. F and other Boolean connectives are derived. Constants use a designated atom. Keep strategic release as a path objective and an [expressiveness boundary](ATL/Expressiveness/FiniteRelease.lean). Dual release is definable. Adding strategic R as a primitive would change the reference language. ATL* and other variants enter only for identified boundary results.
- **Scope of proofs.** Generic games may be infinite. Record finiteness and branching assumptions per theorem. [Finite completeness](ATL/Completeness/FiniteModel.lean) gives `finiteValid_iff_derivable` for individual formulas over finite signatures with a player and a designated atom. Strong completeness for arbitrary premise sets is a separate question.

### Where we stopped

After the [review synthesis](https://github.com/david-arruga/atl-lean-formalization/commit/e6473cbf), the following Lean blocks were developed in order.

1. [Agreement and support](docs/player-support.md) · [cee3373f](https://github.com/david-arruga/atl-lean-formalization/commit/cee3373f). Certificate search agrees with the negation of the elimination rejection test for positive player signatures. The zero-player exception matters. Empty support fails positive tight SAT, while general SAT permits one fresh player. An empty coalition remains legal.
2. [Co-strategies](docs/co-strategies.md) · [0298cddc](https://github.com/david-arruga/atl-lean-formalization/commit/0298cddc). Dual witnesses for failed G and U, and equality of positional and perfect-recall truth on image-finite games. A response depending on a proposal differs from one uniform opposing strategy.
3. [Binary formulas](docs/binary-formulas.md) · [e26aba0a](https://github.com/david-arruga/atl-lean-formalization/commit/e26aba0a). Canonical parsing with arbitrary suffix, exact standalone consumption, size and support transformations. [Four SAT languages and fixed validity](ATL/Encoding/FormulaLanguages.lean) reject malformed input. Raw complementation would accept parse failures. [Total transfers](ATL/Encoding/Validity.lean) have output length bounds. Their machine time remains open.
4. [Explicit games](docs/binary-games.md) · [58661e9f](https://github.com/david-arruga/atl-lean-formalization/commit/58661e9fc510fbe14da79230c7a8591bc020e7ce). The model-checking language now accepts exactly the canonical words whose formula holds at the root. The proofs include arbitrary decidable finite inputs, table order, exact size and rejection of malformed words. The existing profile enumeration is now public.
5. [Deterministic machines](docs/machine-choice.md#common-machine-interface) · [5df2dd70](https://github.com/david-arruga/atl-lean-formalization/commit/5df2dd7023f08d07cb3c9bc8be2134d41b6dd1f8). The first halting time and answer are unique. The head moves at most one position per tick. Complement preserves the run and its time budget. Fixed machine definitions of P and EXPTIME are in place. SAT-024 still needs the cost of the writer, composition and SAT-013.
6. [Local computation](docs/machine-choice.md#verified-integer-tape) · [8e46bfb0](https://github.com/david-arruga/atl-lean-formalization/commit/8e46bfb0b21281aba8687b583771e6232901ca60). A legal row encodes one configuration. The three-cell rule implements each tick. Backward claims characterize cell values and both decision outcomes by the deadline. The proof of `Layout.claim_iff` already allows an arbitrary index type and neighbour maps.
7. [Circular simulation](docs/machine-choice.md#verified-finite-boundary) · [6b517b92](https://github.com/david-arruga/atl-lean-formalization/commit/6b517b921257c549002670db19e87f25d53d0be1). For input length ≤ H, width 4(H+1) preserves every cell through H. The two report theorems in [Clock](ATL/Complexity/Clock.lean) specialize this to explicit and exponential budgets.
8. [Fixed reachability query](docs/machine-choice.md#verified-semantic-reduction) · [37deabf8](https://github.com/david-arruga/atl-lean-formalization/commit/37deabf8ca1f58524aad77752867eccc781ddcb9). Every claim has the winning status predicted by the cell recurrence. At the root the fixed query expresses acceptance. Every play reaches a sink by 2H+2 moves. This is a semantic reduction on typed states and actions.
9. [Numbering and binary transport](docs/claim-numbering.md) · [1c32cdee](https://github.com/david-arruga/atl-lean-formalization/commit/1c32cdee27de054126b97141997eb97bdf9eaf91). States and local actions have invertible indices. Alternating bisimulation transfers all ATL formulas. The fixed query is correct on the generated binary words, with exact state, entry and bit counts. The evaluator stores each round as a vector and the sequence reader splits numeric indices directly.
10. [Log-space transducers](docs/transducers.md) · [7fc34519](https://github.com/david-arruga/atl-lean-formalization/commit/7fc3451977af6630aee6a5cf2cd6b27dee74709d). Equal internal configurations have identical future emissions. The work bound counts all visited cells. Total log-space maps have polynomial running time and output size. The identity map is verified. MC-007 still requires the specific writer in [ClaimSpace](ATL/Complexity/ClaimSpace.lean).
11. [Sequential game output](docs/claim-numbering.md#sequential-emission) · [74d40a79](https://github.com/david-arruga/atl-lean-formalization/commit/74d40a79ec686d02dd196e375f486093f1931593). Every bit agrees with the canonical encoding. After the horizon is known only time-zero claims need one optional input lookup. State and owner loops have logarithmic counter widths. The abstract stream consumer is not restricted in space.
12. [Work-tape counters](docs/transducers.md#binary-registers) · [c25e60a3](https://github.com/david-arruga/atl-lean-formalization/commit/c25e60a3bb7cd45fbf654440e38cddc97d3e8882). Increment and zero test return to the left marker without output. Each visits at most the register width plus two cells including the blank end delimiter.
13. [Register control](docs/transducers.md#register-control) · [be8e03f9](https://github.com/david-arruga/atl-lean-formalization/commit/be8e03f932c55ec32258eb7280a5d6622ff21329). Both operations share eight active states and explicit continuations. A zero test followed by increment preserves the output prefix and reuses the same interval. The bound includes all earlier space usage.
14. [Input length](docs/transducers.md#input-length-from-blank-tape) · [e2d137ef](https://github.com/david-arruga/atl-lean-formalization/commit/e2d137efb8317775adac09f8b9e0d983f06bd7d1). The length machine reaches its first halt at the right input marker with the length in binary, work head at zero and empty output. All visited cells fit within 4 floor(log₂(m+2)) for input length m.
15. [Length continuation and navigation](docs/transducers.md#continuation-and-navigation) · [a08cfc03](https://github.com/david-arruga/atl-lean-formalization/commit/a08cfc03e471ee04be67cbdd8ecb4ff5af8e299b). The length machine hands off to any compatible continuation. The verified round trip from blank tape uses exactly d+3 cells for d length digits. A fixed multiple of d+1 bits suffices for each stream counter. Allocation remains pending.
16. [Scratch marker and padding](docs/transducers.md#scratch-marker-and-padding) · [28946f76](https://github.com/david-arruga/atl-lean-formalization/commit/28946f7659de09765c202f2c937d10cf54a5f9bd). A fixed block of c high zeros preserves the old value. From blank tape the first block and both marked registers fit in d+c+4 cells. The loop over d length digits remains pending.
17. [Dynamic scratch allocation](docs/transducers.md#dynamic-scratch-allocation) · [714919a3](https://github.com/david-arruga/atl-lean-formalization/commit/714919a3cf026e04f15b8ba2f44f593eb24e6d54). The loop restores every length digit and reaches the measured capacity. Its constants describe this implementation. The reference target remains the fixed-formula hardness claim from AHK02, Theorem 5.2.
18. [Adjacent registers](docs/transducers.md#adjacent-registers) · [633a69da](https://github.com/david-arruga/atl-lean-formalization/commit/633a69dac174a337ec13fb0334d7847f6f86549b). Each extra register has the same width as its source. Allocation preserves the earlier tape and halts on the last marker. The register count must be fixed independently of the input.
19. [Two-way register navigation](docs/transducers.md#two-way-register-navigation) · [b9cb7c34](https://github.com/david-arruga/atl-lean-formalization/commit/b9cb7c34fdf3fd7d5f49f7e9ab63aace747238ae). A visit from the right marker to the left and back preserves the tape, input position, output prefix and accumulated space. A same-width replacement preserves the register layout. Combining a visit with an operation remains pending.
20. [Fixed-distance register calls](docs/transducers.md#fixed-distance-register-calls) · [2d8310b1](https://github.com/david-arruga/atl-lean-formalization/commit/2d8310b1400860c38953a7f5d687cbd98f6c7331). A call to a slot strictly to the left preserves accumulated space, input position, output and other slots. The distance is fixed in the control. The blank-tape proof includes allocation and the first call.
21. [Conditional register operations](docs/transducers.md#conditional-register-operations) · [16be5530](https://github.com/david-arruga/atl-lean-formalization/commit/16be55303dd9098ce6620c4376192c968e04a0e2). A zero test can trigger an increment on a different slot. The result bit reports overflow of an executed increment. The combined call preserves the earlier space budget and output prefix.
22. [Terminating register loops](docs/transducers.md#terminating-register-loops) · [cd8875ea](https://github.com/david-arruga/atl-lean-formalization/commit/cd8875ea577bbef6500519809a6fc812542e14f5). A false exit repeats the body. For a k-bit register initially holding v, the trace to the first carry has 2^k − v increments. It preserves all other slots and the previous space budget. The count measures body calls, not ticks.
23. [Decrement with borrow](docs/transducers.md#decrement-with-borrow) · [fb9cf415](https://github.com/david-arruga/atl-lean-formalization/commit/fb9cf415bb8b84ec5f4c47215d6d8a035e666b54). Recoding work bits transfers the increment proof to decrement. Borrow occurs exactly at zero. An increment followed by decrement restores the original tape and returns the original carry, including width zero.
24. [Counted register transfer](docs/transducers.md#counted-register-transfer) · [2760f30f](https://github.com/david-arruga/atl-lean-formalization/commit/2760f30f1dd5a9712f1113fc01ade8a3c104c0a0). The loop performs X unit moves and one final zero test. It leaves the source at zero and the destination at (X+Y) modulo 2^k, with no wrap if X+Y fits in k bits. The two slots must be distinct.
25. [Source-preserving addition and copying](docs/transducers.md#source-preserving-addition-and-copying) · [1c821def](https://github.com/david-arruga/atl-lean-formalization/commit/1c821def82b42801cfc3c96dd23ad91679d3b842). Three distinct slots and a separate home marker suffice. The final destination holds the modular sum, exact when representable. With a zero destination the routine copies the source bit for bit. Only destination digits may differ on return.
26. [Multiplication and accumulation](docs/transducers.md#multiplication-and-accumulation) · [0b9fc5e8](https://github.com/david-arruga/atl-lean-formalization/commit/0b9fc5e8e5b267fa623f38ee31b91ee8ff62a371). The multiplier is consumed, the multiplicand is preserved and the workspace returns to zero. The accumulator receives Z+XY modulo the register capacity, with an ordinary product when Z is zero and XY fits.
27. [Polynomial clock base](docs/transducers.md#polynomial-clock-base) · [4d2b5f20](https://github.com/david-arruga/atl-lean-formalization/commit/4d2b5f20e20644eb4a5ee67c6546e1b3fa8d8bc7). The new scan counts both input markers and all bits. The selected full-width slot contains m+2, the length register is intact and the other allocated slots remain zero. The machine returns to the home marker with empty output.
28. [Fixed power](docs/transducers.md#fixed-power) · [f1a2b2ec](https://github.com/david-arruga/atl-lean-formalization/commit/f1a2b2ec23dc10a7f62d51100e35399fe9e58915). The machine keeps the base and length intact, alternates exact products between two registers and restores the spare and temporary registers to zero. The first halt has empty output and both heads ready for the next routine.
29. [Game deadline](docs/transducers.md#game-deadline) · [01bb20c5](https://github.com/david-arruga/atl-lean-formalization/commit/01bb20c5aedd2623ba47aee61531f0b00a5adcf4). For k = 0, slot zero replaces the base with the deadline. For positive k the power slot becomes the deadline. Every other cell agrees with the power stage. The input cursor is at the left marker, the work head at home and the output empty.
30. [Indexed input lookup](docs/transducers.md#indexed-input-lookup) · [f3d83345](https://github.com/david-arruga/atl-lean-formalization/commit/f3d83345c744fd9424b7e309f7a7ecc86726da1c). Three distinct labels represent absence and the two bit values. The routine clears the prepared index, preserves the deadline, returns both heads and leaves output and space unchanged. The theorem `requested` assumes the request has already been loaded.
31. [Probe dispatch](docs/transducers.md#probe-dispatch) · [41a34b9a](https://github.com/david-arruga/atl-lean-formalization/commit/41a34b9ac498ff05096b225a7065c0ed9df20a7c). The time test preserves its register. At continuation entry the no-request path retains the entire tape, while any requested lookup clears slot 3. Both retain the deadline. The caller must establish the selected continuation's own effects.
32. [Claim address](docs/transducers.md#claim-address) · [321489f6](https://github.com/david-arruga/atl-lean-formalization/commit/321489f6e4f3370cd2e06e195970c68ac2826982). At time zero the time register serves as temporary space while copying the address to slot 3. Lookup consumes the copy. At positive times the machine bypasses both operations. The counters and a cleared scratch slot are still assumed on entry.
33. [Initial claim counters](docs/transducers.md#initial-claim-counters) · [732e1439](https://github.com/david-arruga/atl-lean-formalization/commit/732e143968f3e47cf73aaf7cfb6158958cc9456c). The machine preserves the horizon and length, clears the residual time value and retains zero address and scratch registers. A first probe distinguishes absence and either bit through any fixed Boolean predicate. The output remains empty.
34. [Claim counter advances](docs/transducers.md#claim-counter-advances) · [f507091e](https://github.com/david-arruga/atl-lean-formalization/commit/f507091e762e406d10963dfefe1c7966d3894e5e). Each increment changes only the chosen digits. Given the last address, the machine reaches W, clears the address and advances time, preserving the clock, original length, both head positions, prefix and space. The caller still supplies the boundary condition.
35. [Time boundary](docs/transducers.md#time-boundary) · [124ad74f](https://github.com/david-arruga/atl-lean-formalization/commit/124ad74f439b4350c8f977b057c88bf0f019602e). The time test returns true exactly at H+1. The linked call preserves the tape, both heads, output and space. The combined routine starts at address W and time i ≤ H and ends at address zero and time i+1, returning true exactly when i = H.
36. [Address boundary](docs/transducers.md#address-boundary) · [48c59fb5](https://github.com/david-arruga/atl-lean-formalization/commit/48c59fb5c7162a1032a79eb262236a473f09c4f0). The reversible address test compares against 4(H+1). The linked pair step advances the linear index by one and returns true exactly on departure from the last pair. It preserves the clock, length, clear scratch, both heads, output and measured space.
37. [Pair traversal](docs/transducers.md#pair-traversal) · [264bb6a5](https://github.com/david-arruga/atl-lean-formalization/commit/264bb6a520a81c2069e768e0dda4ddbe09eca9fc). The loop makes exactly (H+1)W body calls, visits each valid pair once in address-first order, and halts at (H+1,0) with the same space usage as initialization. It emits no bits. The [native check](checks/PairTraversal.lean) checks every loop entry on two small inputs.
38. [Ordered claim rows](docs/claim-numbering.md#ordered-claim-rows) · [5cb95598](https://github.com/david-arruga/atl-lean-formalization/commit/5cb955983a48d44d9694c9b3b78d3db693f14c2a). Pair q and cell code x map to global state 3 + Cq + x. The nested order visits exactly the claim IDs once each. The shared-probe fold agrees with the canonical row fold for any bit consumer. Actual bit emission remains open.
39. [Ordered challenge rows](docs/claim-numbering.md#ordered-challenge-rows) · [87c3e0cf](https://github.com/david-arruga/atl-lean-formalization/commit/87c3e0cf4f89b78250b4086e60c60ed27d57b5ba). Challenges occupy the last H W D IDs and need no input probe. Their three targets follow left, center and right order. The empty block preserves the consumer at H = 0. The ordered abstract table agrees with the canonical row traversal for every consumer.
40. [Fixed-word output](docs/transducers.md#fixed-word-output) · [9bf80c33](https://github.com/david-arruga/atl-lean-formalization/commit/9bf80c33219a41a7139cfda23aa132a8edb04777). A fixed word takes one tick per bit and preserves the incoming tape, heads, output prefix and measured space. The first two headers match the first five bits of the canonical word. The state count, root index and complete table still need an actual bounded writer.
41. [Unary header output](docs/transducers.md#unary-header-output) · [337e0153](https://github.com/david-arruga/atl-lean-formalization/commit/337e015337f0777bd3db64dc9df08eafbaa4716f). The transducer consumes a binary register, appends its unary header and preserves peak space. With the state count already loaded, the first three headers agree with the canonical prefix.
42. [State count](docs/transducers.md#state-count) · [030131cf](https://github.com/david-arruga/atl-lean-formalization/commit/030131cf9bbde17fd17a9efdf6ec3e56efeba4ac). A fixed control computes Q from the deadline and machine parameters. Starting from blank tape, the machine emits the canonical first Q + 6 bits and returns to the initialized layout. Scope unchanged.
43. [Binary root index](docs/transducers.md#binary-root-index) · [9434b609](https://github.com/david-arruga/atl-lean-formalization/commit/9434b6098276f0302d4c108ab5fd64a6b5c5dd1d). The machine reloads Q, subtracts one and scans its significant bits to emit the zero root index at the exact field width. The general successor fields still need a writer. Scope unchanged.
44. [Root row fields](docs/transducers.md#root-row-fields) · [adc87169](https://github.com/david-arruga/atl-lean-formalization/commit/adc8716941447bd1585398e40b25aaf8d5a63cad). The first row begins with a false label and the two unary move counts. The machine appends exactly rootCount + 4 bits. The successor list is identified in the word and still needs a machine implementation. Scope unchanged.
45. [Ordered root successors](docs/transducers.md#ordered-root-successors) · [66fc3192](https://github.com/david-arruga/atl-lean-formalization/commit/66fc31927fcd472c570d5e756a1c2f71f9a0f166). The nested visit matches the ordered fields for all root moves, including repeated Lose targets. The proof gives the exact prefix after the row. Transducer emission of these fields remains open. Scope unchanged.
46. [Padded binary emission](docs/transducers.md#padded-binary-emission) · [ea7d5b93](https://github.com/david-arruga/atl-lean-formalization/commit/ea7d5b93848a52a6ec7a7858b6adabd63ff12aeb). A shared scanner handles the root and marked successor indices. Given the marked value in slot 3, it emits the exact field and restores the initialized tape with unchanged peak space. The bound for a wider bank still needs to be connected to initialization. Scope unchanged.
47. [Preparing the index marker](docs/transducers.md#preparing-the-index-marker) · [238d15d1](https://github.com/david-arruga/atl-lean-formalization/commit/238d15d1dfb99783a55f49310b85288d4d442393). The common ceiling now includes twice the state count. After the root move counts, the machine silently prepares the high bit in slot 3. The other cells, both heads and peak space agree with initialization. Scope unchanged.
48. [First Lose field](ATL/Complexity/RootTarget.lean) · [a5425ccf](https://github.com/david-arruga/atl-lean-formalization/commit/a5425ccfe0f92ef3d294072aa26e3ae0dcd8fefc). Control zero may answer false or have no answer. Two increments and the padded scan restore the complete five-slot bank, both heads and the original peak.
49. [Accepting destinations](ATL/Complexity/RootChoice.lean) · [a5425ccf](https://github.com/david-arruga/atl-lean-formalization/commit/a5425ccfe0f92ef3d294072aa26e3ae0dcd8fefc). A fixed legal move has an exact writer for either branch. The first field now has an unconditional theorem.
50. [Fixed address groups](ATL/Complexity/RootBatch.lean) · [a5425ccf](https://github.com/david-arruga/atl-lean-formalization/commit/a5425ccfe0f92ef3d294072aa26e3ae0dcd8fefc). A single coefficient works for every fixed unrolling up to the circular width. Eight groups always fit.
51. [Output segments](ATL/Complexity/OutputLoop.lean) · [a5425ccf](https://github.com/david-arruga/atl-lean-formalization/commit/a5425ccfe0f92ef3d294072aa26e3ae0dcd8fefc). Composition, restart, neighbour visits and exit retain exact bit lists and charge visited cells.
52. [Live target](ATL/Complexity/LiveTarget.lean) · [a5425ccf](https://github.com/david-arruga/atl-lean-formalization/commit/a5425ccfe0f92ef3d294072aa26e3ae0dcd8fefc). Slot four carries the address while the inner routines use the original scratch space. Arithmetic and emission return to marker five.
53. [Address loop](ATL/Complexity/RootLoop.lean) · [a5425ccf](https://github.com/david-arruga/atl-lean-formalization/commit/a5425ccfe0f92ef3d294072aa26e3ae0dcd8fefc). The finite control emits one group before testing the incremented address. It clears the excluded endpoint and restores the extended bank.
54. [Complete root row](docs/transducers.md#complete-root-row) · [a5425ccf](https://github.com/david-arruga/atl-lean-formalization/commit/a5425ccfe0f92ef3d294072aa26e3ae0dcd8fefc). The machine starts on blank tape and uses one coefficient for all words at fixed machine and exponent. The loop preserves the peak reached after extension. The independent game length checks both cuts. The canonical prefix satisfies LogSpaceMap. Scope unchanged throughout blocks 48–54.
55. [Absorbing rows](docs/transducers.md#absorbing-rows) · [a775c18d](https://github.com/david-arruga/atl-lean-formalization/commit/a775c18d14d620cc52875a5afcbee03fba9fa80e). The writer appends Win then Lose, restores the exact root tape and both heads, and retains the root peak. The suffix is precisely the claims, challenges and formula. Scope unchanged.
56. [First claim](docs/transducers.md#first-claim) · [30172f88](https://github.com/david-arruga/atl-lean-formalization/commit/30172f88fec6d58f649d84612b0895e03a912fdf). State 3 proposes an absent control at the initial head. Every triple leads to Lose. The machine retains all copies, restores the bank and both heads, and preserves peak space. The suffix starts with the second claim. Scope unchanged.
57. Second claim. ID 4 checks the first input position and start control before emitting a constant-target row.
58. Live probe and cell groups. A restored input lookup selects the unique winning proposal among all time-zero rows for one address.
59. Time-zero slice. A uniform address loop after the sinks emits all initial claims in order. The suffix contains positive times and challenges, then the formula.
60. Linear pair limit. The reusable loop can stop at H times W, clearing its temporary value and retaining the comparison.
61. Positive claim fields. The local rule selects Lose or the exact predecessor challenge for every triple.
62. All claims. A uniform writer now emits the complete claim block after both sinks, ending at the challenge boundary.
63. A nondestructive divisibility test detects the first column of a linear pair number by counting down a copy.
64. Linear pair rotation. Both cyclic neighbours preserve the time coordinate, even when crossing the seam.
65. Each challenge emits the left, center and right premises in order. Both circular displacements are undone.
66. [Complete reduction](docs/transducers.md#complete-reduction) · [05523c2d](https://github.com/david-arruga/atl-lean-formalization/commit/05523c2d7594f9ea8e048b348ae80030d5fab304). The challenge loop and formula append finish the exact word at the claim writer's peak. `ChallengeBlock.hard` applies `hard_of_writer` with no special answer required at control zero.
67. Bound signature sizes, the transition sum with multiplicities and formula size on decoded words.
68. Prove that a flat loop of checked indices consumes precisely the dependent profile table.
69. Check positive menus by division and show each multiplication on return stays within the supplied budget.
70. A row scan checks the residual capacity and every index. Its suffix agrees with the dependent decoder for any number of rows.
71. Prove soundness and completeness of a bounded prefix-tree validator with a pending counter and no syntax allocation.
72. Validate the entire input before decoding. Success is equivalent to a canonical game word and supplies all size bounds.
73. Count attempted fields with a compositional bound that includes failure and preserves the exact index suffix.
74. Instrument menu and row validation and prove the same result and unused suffix, with no charge for unvisited rows.
75. The complete validator attempts at most N+1 fields on any N-bit word and at most N on valid inputs.
76. Tabulate every predecessor result once per sweep. Prove correctness for X, G and strong U with a bound on all transition probes.
77. Prove all-state semantic correctness, exact sweep counts and at most nodeCount times states times transitions probes.
78. Read the encoded formula into reversed instructions without a syntax tree. Their length equals the occurrence count.
79. Execute the reversed code on arbitrary stack tails. Every program prefix is safe and the final report agrees with recursive evaluation.
80. At every instruction boundary, bound total transition probes, predecessor sweeps and the truth bits on the evaluation stack.
81. Reject malformed words before table allocation. The stack evaluator returns exactly the modelCheck answer on every word.
82. For every word bound validation attempts and successful reports. At every execution boundary prove quadratic live truth bits and sweeps and cubic probes.
83. Prove the mixed-radix position of each profile, injectivity, and a one-pass accumulator bounded by its final value.
84. Read a single field from the original table with an exact offset. On validated rows lookup always succeeds, so its fallback is unreachable.
85. The flat validated evaluator agrees with the entire instrumented report on every word. Malformed successors cannot be hidden by a default.
86. Derive the absolute successor offset inside the entire pointed word and prove exact readback at every state and profile.
87. Any list up to the verified probe count has total forward prefix lengths and total action digits each at most N^4/3.
88. Instrument the two side-profile builders including every suffix level and bound the combined charge per sweep.
89. Charge all side lists on the reversed instruction schedule. Three times their combined entries is at most four times the fourth power of the bit length.

Blocks 67–89 · [a8492b92](https://github.com/david-arruga/atl-lean-formalization/commit/a8492b92c0faacd75c8522db359d1cc55e31b29d). [FlatEval.cost](ATL/Encoding/FlatEval.lean) covers arbitrary inputs, including failed validation. For N bits there are at most N+1 validation attempts. A successful evaluation uses at most N²/3 predecessor sweeps and N³/3 transition probes. The separate [sweep diagnostic](checks/SweepSeparation.lean) exhibits q² probes on q self-loops for a fixed two-node formula. These bounds do not establish MC-005 or MC-006.

90. Define exact live segments from arbitrary configurations. Relate them to first halt and compose by adding ticks.
91. Route both exits of a local machine to chosen controls, preserving all live steps. Initial calls imply first halt.
92. Compose checks with rejection on failure, adding no transfer tick. Handle immediate exits explicitly.
93. A local suffix and its end blank suffice for unchanged-tape scans even with unrelated data elsewhere.
94. A four-control scanner consumes d+1 ticks on success. A zero or missing header rejects at the offending cell within the remaining length plus one.
95. Any fixed header count has a first halt within N+1 ticks on every word. Success leaves the exact suffix, failure stops at the offending cell.
96. Recognize the exact three-field game prefix. Early rejection agrees with modelCheck and is independent of the continuation.
97. Isolate the uniform continuation on all suffixes and prove that its polynomial tick bound suffices for MC-006.
98. Translate two finite lists around the head to the integer tape. Prove exact one-tick left, right and stationary writes.
99. Prove forward and reverse scans with one tick per cell, including exact writes and a trailing blank representation.
100. Use four phases to halve the active unary count, preserving field length and detecting when another round is needed.
101. Each successful round marks one more input digit, preserving its value. A missing digit stops at the blank.
102. Prove tick-exact rewinding, restoring the unary field and unmarking the processed digits without moving past the suffix.
103. Prove the logarithmic round count with a bit-length budget, including interrupted scans at every short suffix.
104. Relate the loop representation to the literal initial tape and absolute cursor after the three headers.
105. A uniform decision machine checks all three headers and availability of the start field in quadratic time. Failure implies modelCheck is false.
106. Separate the marked field from cleanup. The same availability theorem holds, and comparison can now consume the marked field.
107. Prove the low-end comparison recurrence and equivalence between the numeric test and readIndex at the prescribed width.
108. Encode the comparison flag, halving states, tag search, pop and cleanup as a fixed finite control.
109. Second sweep halves the bound and unmarks the lowest outstanding digit. Its update preserves ordered comparison.
110. An induction from the right proves the comparison flag, a quadratic tick bound and full restoration for either numeric outcome.
111. Compose width, comparison and advance. Any complete start field yields the same answer as readIndex and restores the tape.
112. Decide the three positive headers and numeric start field together, with exact restored tape and row cursor on success and bounded failure.
113. Prove first halt within 16(N+2)^2 ticks on all words, exact continuation at the first row, and polynomial closure conditional on the remaining computation.

Blocks 90–113 · [7d1f32cf](https://github.com/david-arruga/atl-lean-formalization/commit/7d1f32cfc6c63ad2a264cae982781f60488057c8). [RowHandoff.complete](ATL/Complexity/RowHandoff.lean) proves a first-halt time for a necessary prefix condition. A positive result leaves an arbitrary suffix, which may be empty or malformed. [The next implication](docs/decision-prefix.md#tick-accounting-and-remaining-work) requires a single continuation over all signatures and suffixes. The [row-cursor check](checks/RowCursor.lean) verifies one extra tick only under an explicit promise about the input.

114. Prove translation invariance of live paths. A leading blank now represents cell -1 without adding an input symbol.
115. Define the fixed controls and tape layout for consuming bits or positive menus using the original unary counts.
116. Recover either unary header by a measured sweep over arbitrary data and crossed-out units. The guard is the real left blank.
117. Cross out exactly one active unit. Distinguish the last by the preceding delimiter or blank, including singleton counts.
118. A full return removes the sole payload tag. On the final iteration it also restores the entire original count.
119. Validate a single bit or positive menu. Empty input, zero menus and unterminated menus halt in rejection.
120. Both outcomes take at most d times (3N+16) ticks from a d-unit positive count, preserving the original length budget across iterations.
121. Package a reader contract with an exact suffix, nondecreasing final cursor, restored tape on success and additive composition on the same input.
122. The counted reader costs at most 4(N+2)^2 ticks. It works after any intervening binary data and restores the exact original input on success.
123. Compose the mask and menu directory over arbitrary preceding row data. The reader restores all cells and costs at most 8(N+2)^2 ticks.
124. Through the first menu directory, the original one-tape machine model needs at most 24(N+2)^2 ticks. Success exposes the exact suffix.
125. The directory machine locates the first table on encoded inputs, rejects soundly and decides its prefix language within 24(N+2)² ticks.
126. A finite control increments a unary digit or clears it and carries, with exact paths including a radix of one.
127. The guarded sweep returns to its stop in at most twice the directory length plus two ticks, including full carry.
128. The counter advances by one below the product and carries out at the final position, preserving the unmarked directory.
129. The initial counter is the literal reversed menu window, and each ready value identifies a canonical profile of the same rank.
130. A streaming traversal with fuel bounded by payload length plus one agrees with RowScan.successors even on malformed suffixes.
131. A finite loop combines a checker and a carry machine with explicit stationary ticks on every continuing branch.
132. The carry is a bounded Call between absolute tape positions with arbitrary exterior cells and explicit guards.
133. Given a physical field reader, the guarded table loop realizes RowScan.successors within (floor(payload length / width)+1)(B+2D+4) ticks.
134. A five-state field control checks a single-bit index and preserves previously visited bits on the guarded tape.
135. For q equal to one or two the guarded table reader is concrete, including invalid codes, truncation and the full mixed-radix iteration.
136. A cleanup sweep restores every visited bit and reaches the suffix in the consumed length plus two ticks.
137. Guarded one-bit table calls take at most 4(W+D+2)² ticks and restore the whole framed tape on success.
138. All canonical profile lookups agree with the first row at the returned suffix. A polynomial continuation for every accepted prefix suffices for MC-006.

Blocks 114–138 · [883f8d48](https://github.com/david-arruga/atl-lean-formalization/commit/883f8d488c54725acc1ed6f4bfa8d1ccb199d320). [TableHandoff.complete](ATL/Complexity/TableHandoff.lean) runs directly on the original input. [MenuStream.agrees](ATL/Complexity/MenuStream.lean) proves exact functional agreement for arbitrary widths. [GuardedTable.complete](ATL/Complexity/GuardedTable.lean) has a physical time bound for a different entry layout and a preselected one-state or two-state control. [DirectoryDecision.polynomial](ATL/Complexity/DirectoryDecision.lean) still requires uniform evaluation on every suffix.

139. Insertion at any binary suffix preserves the left context and returns to the new marker in exactly 2W+2 ticks.
140. Deletion returns to the original cursor in exactly 2W+3 ticks after restoring the suffix, including empty input.
141. Both calls have exact absolute positions and tape contents for arbitrary left windows. Their round trip restores the input in 4W+5 ticks.
142. A pair of raw zeros can be inserted in 4W+6 ticks. The counted reader then sees an ordinary input.
143. The backwards search traverses precisely the positive menu directory, turns at the pair and installs the guard in 2D+5 ticks.
144. The stop insertion and search produce exactly the guarded table frame and its absolute start address.
145. Starting at a menu cursor after the player count, the machine either rejects invalid menus or reaches the prepared frame within 6(N+4)² ticks.
146. A linear deletion sweep transports both visited-bit symbols unchanged and removes only the designated stop.
147. Three measured deletions remove stop, guard and spare zero while preserving all visited bits and returning to the first menu.
148. The final sweep restores a nonempty marked table and halts exactly at the unread suffix on the original input.
149. Every successful nonempty table can leave the frame in at most 7(D+W)+14 ticks with the exact original tape and cursor.
150. On ordinary input, invalid menus reject and valid directories reduce table reading to just the single-field premise, with a uniform budget.
151. The physical row reader agrees with RowScan.row including failure, assuming the field contract at that header. The hypothesis preserves access to the state count.
152. A concrete one-bit reader takes at most 16(N+4)² ticks per row and composes for any fixed row count.
153. A one-tick branch chooses a continuation from the next bit and rejects a missing bit.
154. Reader dispatch preserves exact cursors, rejection and the larger branch budget plus one.
155. The on-tape grammar recognizes exactly the three legal one-bit size and start patterns and checks all their rows.
156. The machine for games with at most two states reaches the query or rejects in 33(N+4)² ticks on every binary word.
157. The accepted language consists exactly of canonical game blocks with at most two states plus an arbitrary suffix. Valid inputs leave precisely the formula.
158. A larger finite alphabet can separate a hidden interval from the simulated tape. Writes commute with the address embedding.
159. The simulator triples the control states and retains the movement direction. Hidden data is crossed without any rewrite.
160. Crossing the hidden interval in either direction and resuming costs at most width plus one ticks, including zero width.
161. Uniform simulation preserves the answer and address embedding for arbitrary live calls with slowdown at most G+2.
162. A finite scanner validates an arbitrary state index past a hidden interval in at most 16(N+2)³ ticks, including short and out-of-range fields.
163. Five additional symbols encode both raw bits and all three existing work values. The physical tape realizes the expanded input exactly.
164. Finite controls rewind from the stop, skip three headers, hide the intervening symbols and locate the first unvisited bit or blank.
165. A linear preparation call constructs the scanner input from three unary headers, arbitrary framed data and visited bits.
166. A reverse sweep marks the newly validated bits and restores the hidden region, then a forward sweep returns to the delimiter.
167. Absolute tape and head equations preserve the old visited region, mark precisely the new field and place the head one cell before the stop.
168. One fixed machine checks arbitrary-width fields from the stop in 20(N+2)³ ticks, including all invalid inputs under the framed layout.
169. Alphabet extension preserves every live path and call at exactly the old time, including the initial input representation.
170. Every ready counter yields a safe five-value interval. The checked length is the original word plus the three inserted cells.
171. The enlarged field checker and lifted carry now iterate together with a uniform input-based fuel bound even on truncation.
172. The menu and successor machine restores ordinary input after reading arbitrary-width tables, with no external choice of state count.
173. All positive signatures now have the same complete row machine on the original input with a 40(N+5)^4 tick bound.
174. From the original input the first complete arbitrary row is validated or rejected within 56(N+5)^4 ticks on all words.
175. The accepted prefix is exactly one positive-signature game header, in-range start and complete first row. Rejection implies modelCheck false.
176. Direct finite control dispatch agrees with Fin.cases at every index. The composed row machines now use it for nondependent branches.
177. A separate proof checks that a supplied countdown in negative cells survives an arbitrary row call. Initialization and decrement remain open.

Blocks 139–177 · [233df4bb](https://github.com/david-arruga/atl-lean-formalization/commit/233df4bbbbd30eb482550477902e686a84486e38). [WideHandoff](ATL/Complexity/WideHandoff.lean) proves that a valid game leaves the exact later rows and formula. Rejection implies rejection of the full input. [WideRow.reads](ATL/Complexity/WideRow.lean) can start after arbitrary intervening binary data beyond the three headers. [SmallExact](ATL/Complexity/SmallExact.lean) reaches the query for one-bit games, with rejection of larger counts by design. Both successful runs restore the entire initial tape. The separate [row countdown diagnostic](checks/RowCountdown.lean) proves compatibility with an already supplied negative-address counter. No initialization or decrement has been assumed in the main theorems.

178. Promote the negative-interval row proof to the library for use in the outer loop.
179. A translated finite window represents the exact supplied bank, including zero filled cells and arbitrary spare blanks.
180. A copy round restores the header bit, appends one negative cell and returns to the next bit in 2(U+j)+3 ticks.
181. The copy loop handles every unary length and returns across an arbitrary gap to a tagged bit or blank.
182. Finite selector controls reach the player, atom or state count. Copying and returning costs at most 4(N+2)² ticks.
183. Starting on the original word, the state selector constructs exactly q negative units, preserving every input bit and the cursor.
184. One pop deletes exactly one unit, returns to the cursor and reports whether to continue in 2(j+U)+6 ticks.
185. The finite outer loop validates exactly the stored number of rows or rejects immediately on the first failure. Exhaustion restores the ordinary tape.
186. A uniform reader now consumes exactly q canonical rows from a genuine header in at most 50(N+5)^6 ticks.
187. A single decision machine checks all game rows from cell zero and returns the exact suffix in at most 66(N+5)^6 ticks.
188. Acceptance yields exactly the canonical game block. The reference validator reduces to TreeScan.valid on the returned suffix.
189. The final zero of an atom tag supplies a temporary stop without insertion. Cleanup restores the tag and index, returning to the precise suffix.
190. A finite control checks an index against the third count after a zero tag and restores the original tape in at most 22(N+2)³ ticks.
191. A reversible tag and measured sweep add a pending tree at any cursor. Repeated pushes implement a fixed arity.
192. Lifting a payload check over the bank preserves success and failure. Each successful token adds its exact child count.
193. A single bit dispatch on the supplied tape handles a missing tag bit and passes the consumed tag to the next control.
194. One extra unary header lets the existing controls check player masks and atom indices without changing their bounds.
195. Three bit branches agree with TreeScan.token on every suffix. Both reserved codes and truncated tags reject.
196. The uniform pending loop agrees with TreeScan.run whenever fuel exceeds the unread length. Its last branch inspects the actual blank.
197. One push starts the complete formula check and the machine rejects trailing data. The bound on a prefixed word is 42(N+3)^5 ticks.
198. The query phase writes a dummy header on cells −2 and −1, preserving the original cursor. TreeReader now also proves exact tape and final head on success.
199. An accepting end check permits a linear rewind which erases the dummy header and leaves the original word at cell zero.
200. The formula machine now starts at the real query cursor on the original input. Acceptance restores cell zero and all tape contents.
201. A uniform decision machine recognizes exactly the canonical image of encodeGame within 111(N+5)^6 ticks. It restores the input on acceptance.
202. MC-006 is equivalent to a uniform polynomial-time evaluator on canonical words. The proof pays validation cost and permits different alphabets.
203. The remaining promise can use the unguarded FlatEval frame and instruction body directly. On every encoded game they return the exact proved summary.
204. A persistent Boolean track preserves every simulated call with the original number of ticks. Writing a boundary costs one stationary tick.
205. Marked addresses are strictly ordered and inside the payload. Instruction decoding at the addresses recovers the original list.
206. On a well-formed instruction forest the finite loop marks each start once, consuming the complete payload and restoring the pending bank.
207. From the ordinary query cursor, the marking pass preserves all input bits and terminates on the right blank with the two dummy bits in negative cells.
208. One finite machine marks canonical inputs from cell zero within 112(N+5)^6 ticks. Descending addresses recover the exact instruction stream of load.
209. The total preparation machine validates, marks exactly the instruction starts, preserves the original nonnegative symbols and halts at the right blank on acceptance.

Blocks 178–209 · [0826c3ff](https://github.com/david-arruga/atl-lean-formalization/commit/0826c3ff65b7906b1099a21747433fdf7cce4f9b). [WordValidator](ATL/Complexity/WordValidator.lean) checks every row and exactly one formula, restoring the initial configuration data on success. [EvalContract.membership_iff](ATL/Complexity/EvalContract.lean) leaves a uniform polynomial machine for the unguarded computation on canonical inputs. [ProgramMarks](ATL/Complexity/ProgramMarks.lean) gives first halt, exact marks and original nonnegative symbols. [ProgramIndex.loaded](ATL/Complexity/ProgramIndex.lean) identifies the abstract reverse order with the loader.

210. A four-state predecessor machine moves strictly left, stops at the next mark or the blank delimiter, and preserves every cell in distance plus one ticks.
211. The actual indexed tape satisfies a descending-address invariant. Each call consumes one address or reaches the delimiter at −3. Arbitrary storage below −3 is allowed.
212. The exact descending trace visits the loader addresses. A finite loop with an empty body reaches −3 in N+5+3L ticks for L syntax nodes, with no tape changes.
213. A single machine validates, indexes and traverses all marked starts on every valid word. Invalid words halt in preparation. The walk adds at most 2N+5 ticks.
214. For a nonempty schedule, a finite driver executes returning bodies with exactly N+3+3L additional ticks. Each body may update the stack below the delimiter.
215. Each vector uses q truth cells and one separator, with the top furthest left. At most L live entries fit in N(N+1) cells. The program and delimiter stay unchanged.
216. Each reversed address exposes exactly the encoded operator followed by its actual remaining suffix, including variable-width payloads.
217. A uniform body implementing each successful bounded stack step produces the exact singleton evaluation tape. The local hypothesis is still open.
218. Polynomial uniform step and readout machines suffice for MC-006. The theorem includes loader, driver, all-word validation and first halt. Neither remaining machine is assumed to exist unconditionally.
219. Absolute sweeps preserve arbitrary exterior cells. Every stored cell between the top and the delimiter is occupied.
220. A finite entry scan reaches the top in stack length plus two ticks, including empty stacks. The return scan stops at the delimiter.
221. The finite map control changes each bit in one tick and consumes the following separator in one tick. Exterior cells are arbitrary.
222. At the delimiter negation implements the semantic top update in exactly 2S+3 ticks for S stored cells, returning to the delimiter.
223. The stack scans and negation now work over any base blank at and below −3. This permits a temporary return marker in the program.
224. A spare symbol is disjoint from all ordinary and marked data bits. Saving and restoring an instruction commutes with replacing the stack.
225. A return marker lets any delimiter routine resume at its own marked address j in exactly 2j+8 extra ticks, even when stack height changes.
226. The negation handler satisfies Handles on the actual indexed tape. Its exact time is 2S+2j+11 for S stack cells and address j.
227. Finite branches read the projected bit without losing marks. A three-tick rewind restores the original instruction cursor.
228. Three projected branches plus rewind select the appropriate operator in six ticks. The negation proof holds for arbitrary other branches.
229. Measured prefix sweeps and point updates address an arbitrary stored suffix without reconstructing the lower stack.
230. A fixed eight-state control erases one upper bit, carries its value across the remaining upper bits and skips the processed lower prefix.
231. One bit pair is combined and marked. A left sweep to the first blank returns to the next upper cell in a total of 2q+3 ticks per round.
232. The full binary loop writes exactly zipWith on equal-width lists. It erases one separator, clears every temporary mark and ends beyond the surviving vector.
233. Disjunction satisfies Handles with a polynomial bound, merging exactly two reports at the physical tag and preserving the lower stack.
234. For all six tags a single switch now needs only atom, X, G and U handlers and a final readout. The conditional polynomial criterion incorporates both verified Boolean branches.
235. The delimiter machine pushes one bit or separator on any dense stack in 2S+3 ticks. Partial vectors need no padding.
236. A uniform control reads an unmarked data bit at address j and pushes that value without changing the source. It costs 2S+2j+13 ticks and returns to j.
237. The encoded state row starts after exactly the earlier flattened rows. At the specified atom offset the indexed tape contains the ordinary label bit, never an instruction mark.
238. A separator call and q copies at the specified label cells build exactly the semantic atom vector. The schedule bounds copy ticks only and excludes navigation.

Blocks 210–238 · [e7789775](https://github.com/david-arruga/atl-lean-formalization/commit/e77897754b94a28763b7f84e9b06c483f2c7a13b). [IndexedCall.complete](ATL/Complexity/IndexedCall.lean) appends a read-only traversal to validation and indexing. [StackDriver.compiled](ATL/Complexity/StackDriver.lean) links returning handlers to the exact singleton evaluation tape. [BooleanCore.sufficient](ATL/Complexity/BooleanCore.lean) states the remaining uniform hypotheses. [AtomCopies.assemble](ATL/Complexity/AtomCopies.lean) links the output tapes of the copies without claiming any head movement between them.

239. A temporary field representation stores the current and original index on the same cells. Reversing the field for arithmetic preserves its numeric value.
240. An eight-state control traverses the encoded register exactly to the low bit, using the next mark or right blank as boundary.
241. The low-to-high pass implements fixed-width subtraction exactly, with a different final control for underflow. High digits after the first one are unchanged.
242. The underflow branch restores every original binary digit and returns to the tag fence in exactly twice the width plus two ticks.
243. The label pin records both possible values. The control restores it on either return, moving one position only on a successful debit.
244. One positive round moves the row cursor by one and decrements the same-width counter. The terminal round restores every digit and stays at the selected bit.
245. Lookup from the beginning of a label vector now has a first-halt call with exact distance-sensitive tick count and complete tape restoration, assuming a fenced register.
246. Every marked instruction ends at a mark or the right boundary. There is no intervening mark, even for variable widths.
247. Each atom has exactly the original unmarked payload digits under the index projection, including the last atom. The next cell stops the register scan.
248. From any actual row start the fixed control selects the correct label in quadratic time, restoring the tape and the entire partial stack. It assumes the temporary tag fence.
249. Generalized the existing copy proof to bases with an intact prefix and arbitrary suffix, preserving all prior interfaces. An outstanding tag fence can coexist with the return symbol.
250. A single machine now reads the atom index and copies the selected value from any genuine row, preserving both the tag fence and the lower stack.
251. A passive three-valued track simulates a six-symbol reader tick for tick and distinguishes both kinds of marks.
252. The original width machine works with any finite strip before cell zero, with the original quadratic time bound independent of that strip.
253. A finite projection reader crosses all three headers and the binary initial-state field on a tape with arbitrary finite left storage.
254. On the real fenced program with any stack of truth bits and separators the prefix reader reaches the first label and restores the entire tape.
255. From an atom at j the control marks the final tag zero and rewinds to −3 in j+8 ticks without touching any stored region.
256. The rightward exit finds the fence, restores the exact original zero, and resumes at j. The new stack height is unconstrained.
257. A complete machine starts at the marked atom, constructs the first truth bit with its separator and returns to the tag with the input intact. This is the entire atom step for one state.
258. The projected reader also works at final readout. From −3 it reaches the first cell after the start index, with the singleton stack intact.
259. A destructive right stop isolates exactly the headers and start bits for the last operation. Three ordinary header scans return to the first start digit.
260. The tape setup now exposes the designated-state index at its exact original width. The atom register can read every digit between the new fence and stop.
261. The same selector crosses the separator and negative blank and lands at the bit of any singleton region indexed by the initial state, including both endpoints.
262. A uniform readout now returns the correct answer for any singleton report and any initial state, including false, within 20(N+2)^2 ticks.
263. The new sufficient condition for MC-006 assumes only uniform polynomial handlers for atom, X, G and strong U. Final readout is supplied by the library.
264. A bounded per-row sample on any partial stack now has an explicit polynomial budget. Defined uniform contracts for reaching the last row, the preceding row and exhaustion.
265. Given the two navigation controls, one finite loop visits all rows backwards and produces exactly the atom report. The proof charges every handoff and preserves the lower stack.
266. Under explicit polynomial last-row and previous-row navigation contracts the atom control satisfies Handles with a derived polynomial, including setup and return.
267. A uniform polynomial pair of row-navigation machines and three strategic handlers suffice for MC-006. No existence of those controls is claimed.

Blocks 239–267 · [ba7717de](https://github.com/david-arruga/atl-lean-formalization/commit/ba7717de2a5fbd973dc74e895ec396a72fca9a39). [LabelLookup.exactCost](ATL/Complexity/LabelLookup.lean) measures each register selection. [FirstAtom.sample](ATL/Complexity/FirstAtom.lean) includes tag entry, first-row navigation, sampling and exact return. [RegionAnswer.readout](ATL/Complexity/RegionAnswer.lean) supplies the final decision on a singleton region. [NavigationCriterion.sufficient](ATL/Complexity/NavigationCriterion.lean) still requires [row links](ATL/Complexity/RowNavigation.lean) and the strategic handlers.

268. A single extra bit per symbol preserves all existing calls tick for tick and is clear on ordinary input. A stationary write sets one row mark.
269. The specification of row marks agrees with the exact flattened offsets of all states, including unequal row lengths.
270. Every label lies strictly before the next row cut. Row starts increase strictly and no mark lies in the interior.
271. A one-tick stamp precedes each WideRow call. The original countdown and its removal preserve the extra bit even on the final row.
272. The uniform countdown loop marks every row start, stops at the exact formula cursor and removes the entire counter.
273. Prefix processing and bank construction start from the original tape. The entire row stage costs at most 50(N+5)^6+N after prefix processing.
274. One promised finite machine produces both independent mark tracks in at most 113(N+5)^6 ticks. It finishes at the right blank.
275. Verified read-only sweeps and polarity reversal on the enlarged alphabet, preserving every live tick.
276. The shared left scan lands exactly on the previous row start in its encoded length, independently of the stack and fence.
277. The last row is reached by crossing the game to the first program mark and backing up one row. The exhaustion case reaches the delimiter at −3.
278. A linear backward scan finds the preceding start. At row zero the control restores the selected label cursor through the measured prefix and lookup routines, returning false.
279. The three row-link obligations hold on the stamped representation in 20(N+2)^2 ticks per call. The representation-independent contract specializes exactly to the former one at identity.
280. The measured reverse loop carries the row-start bit through every sample and produces a complete atom vector in state order.
281. Proved an unconditional atom handler with exact stack output and cubic tick bound.
282. Implemented bit selection and rewind on row-marked symbols.
283. Verified six-way dispatch with six overhead ticks and either return value.
284. Proved bounded reverse execution with early rejection and exact stack on success.
285. Composed validation, preparation, early exit and readout on every word.
286. Bounded all-word time by a polynomial of degree max 6 (d+1) for degree d handlers.
287. Reduced the remaining sufficient condition to uniform X, G and strong U implementations.
288. Proved an unconditional all-word propositional decider in P on arbitrary games with a sextic bound.
289. Proved reverse mixed-radix comparison of ranks, including singleton menus and empty masks.
290. Proved an exact predecessor search on absolute successor fields via two table ranks.
291. Compared two odometers digit by digit without division and proved agreement with the rank test.
292. Verified complete sequential folds with final overflow, reset and no rank arithmetic in the loop.
293. Proved the two nested scans return the exact next bit and reset each odometer.
294. Matched all X, G and strong U truth vectors at arbitrary depth without assigning the old probe counts to the new search.
295. Related each eager fold to its ordered visits and every carry event to a local tape call.
296. Proved lexicographic pair order and the sum of squared row sizes bound by the squared transition count.
297. Reduced MC-006 to three uniform polynomial-time stack replacements for the two-counter vectors.

Blocks 268–297 · [3c32ba0d](https://github.com/david-arruga/atl-lean-formalization/commit/3c32ba0d4e8c5fb80f83dd4a74d618bcdecfce31). [DualIndex.call](ATL/Complexity/DualIndex.lean) prepares both indices from ordinary input. [IndexedAtom.atom](ATL/Complexity/IndexedAtom.lean) visits all variable-length rows on the enlarged alphabet. [BooleanDecision.bounded](ATL/Complexity/BooleanDecision.lean) gives 300(N+5)⁶ ticks on every word. [CounterPairs.sweep](ATL/Complexity/CounterPairs.lean) counts candidate and reply pairs. [CounterCriterion.sufficient](ATL/Complexity/CounterCriterion.lean) isolates the three remaining machine hypotheses.

298. Proved that equal-width unary digits agree precisely when the spent suffixes encode the same count.
299. Verified finite packing and projection of two menu symbols and a mask bit per cell.
300. Implemented an eight-state comparison control and verified single-cell paths in both directions.
301. Located the full reversed menu including its left guard and right stop in arbitrary list contexts.
302. Verified cell-by-cell masked digit comparison for every equal-width pair, ignoring mask bits outside delimiters.
303. Verified the whole right-to-left comparison and stability of mask locations under equal-shape changes.
304. Proved the framed rank-agreement call in exactly twice the menu width plus two ticks with full head and tape restoration.
305. Lifted either counter machine to the common tape without changing the other track or mask.
306. Both carry controls return to the comparison cursor and preserve the other counter in at most twice the width plus three ticks.
307. Verified both embedded phases of a finite accumulator loop independent of row size.
308. Counted stationary handoffs and proved return of the final accumulated value on counter overflow.
309. Compiled the eager Boolean folds with a changing tape invariant, exact final tape and a linear number of bounded rounds.
310. Implemented a truth-bit reader with a reversible spent prefix and proved the outward and return sweeps.
311. Proved exact circular reads in 2j+6 ticks at offset j, including full reset at the last bit.
312. Synchronized the cyclic truth stream with the reply rank and the overflow reset of MenuCarry.
313. Verified eager composition with a finite saved bit and no hidden transfer ticks.
314. Proved physical comparison, synchronized truth read and both advances on the same pair of framed tracks.
315. Proved an unconditional finite predecessor search and reset on prepared frames using nested loops.
316. Connected every scheduled pair and proved the exact strategic bit and reset within 10(N+2)^3 ticks for a prepared row.
317. Proved bounded left and right traversals on arbitrary intervals of the packed tape.
318. Located each gap of unary units between consecutive delimiters and the left guard.
319. Verified writing one delimiter and updating the temporary visited interval without touching exterior cells.
320. Proved an exact two-way sweep that writes one mask bit and detects the next delimiter or guard.
321. Lifted the reader through a partially written overlay and verified finite dispatch from the read bit.
322. Verified one synchronized read-and-paint step on fresh frames, detecting the next player from the tape.
323. Verified one sweep per player from the physical guard condition, including reset of the contiguous mask wheel.
324. Proved an exact mask specification supported only on delimiters and verified stream order.
325. Distributed or erased the mask with two physical passes, preserving both menu tracks and the source stream.
326. Composed installation, search and erasure in 20(N+2)^3 ticks with all mask bits initially and finally clear.
327. Implemented creation and erasure of the second menu and verified the downward writing sweep.
328. Verified filling and vacating the second menu in exactly twice its width plus two steps on each call.
329. Proved physical search from one menu and a blank reply window with restored tape in 21(N+2)^3 ticks.
330. Reduced the local input to raw menu, reversed mask, successor bits, guards and a blank reply window.
331. Proved physical predecessor correctness for the raw frame by matching the hit bits to table order including multiplicities.
332. Located the truth vector and the actual successor digits under two explicit temporary boundary cells.
333. Proved physical one-bit lookup in 8(N+2)^2 ticks on a fenced field, returning one cell beyond the selected bit.
334. Linked all hit ordinals to actual encoded successor fields and locally bounded truth lookups.

Blocks 298–334 · [98206c0e](https://github.com/david-arruga/atl-lean-formalization/commit/98206c0e9c0fc4a5f76a355f561b2f5950c84521). [MaskRound.compare](ATL/Complexity/MaskRound.lean) compares aligned counters in 2D+2 ticks. [FoldExecution.run](ATL/Complexity/FoldExecution.lean) realizes each eager fold with changing tape contents. [GameQuery.call](ATL/Complexity/GameQuery.lean) includes the second menu copy, reversed mask distribution, search and cleanup within 21(N+2)³ ticks. [HitCall.bound](ATL/Complexity/HitCall.lean) gives 8(N+2)² ticks per fenced successor lookup. The two estimates concern different initial tapes.

335. Generalized interval traversal to any finite work alphabet.
336. Verified a finite code for the lookup symbol, row position class, temporary saved bit and optional stream bit.
337. Lifted every 21-work-symbol path to the decorated tape and verified one-cell replacements.
338. Proved local reversibility for input bits and blank, with all other cells fixed.
339. Identified the exact two-fence tape and proved both undo laws without restrictions on adjacent tags.
340. Proved exact outward and return passes, each of width plus one ticks, with both neighbours saved.
341. Reached the vector without external positioning and performed the lookup with all auxiliary data preserved.
342. Restored both neighbours in the correct order and halted at the next field for true and false.
343. Proved an autonomous successor call with exact restoration and 10(N+2)^2 tick bound from one tag to the next.
344. Proved exact successor cuts and the unique initial and terminal positions of a regular row.
345. Represented contiguous output independently of field width and proved the exact one-cell extension.
346. Pinned the return address and found the first free output slot without a numeric counter.
347. Proved one compact write in twice the distance to the table start plus two ticks, including cleanup and continuation.
348. Proved physical iteration for a bounded step and a final rewind to the unique first tag.
349. Built the complete contiguous hit stream in table order from an explicit tag directory, restoring input and head within 14(N+2)^3 ticks.
350. Specified a partial directory from endpoint tags and one distance marker beyond the table.
351. Verified the outward stroke to the first unused unary clock cell and the temporary return pin.
352. Proved one-cell increments and exact clock erasure at the distance marker including unit width.
353. Verified pin removal and the priority of the terminal tag over a new interior cut.
354. One bit round takes exactly twice the remaining table length plus twice the spent clock count plus four ticks.
355. Proved directory construction from endpoints and a single width marker with exact counter reset at table exhaustion.
356. Generalized the stream proof to retain a width marker and verified the rewind from the constructed directory.
357. Erased interior tags in exactly twice the table length plus one ticks, retaining endpoints, width marker and output.
358. Built the complete stream without interior tags within 17(N+2)^3 ticks, preserving the original vector, word and three markers.
359. Moved a header boundary one cell left while distinguishing the last remaining bit.
360. Proved an exact two-way transfer of one width unit, including consumption of the final header pin.
361. Verified transfer of the full distance, consuming both source pins and stopping at the first table entry.
362. Transferred width from the initial-state index and produced all hits within 20(N+2)^3 ticks using only endpoint information.
363. Removed the external marker without mistaking any true hit for it and returned to the first successor.
364. Proved the complete 21(N+2)^3 tick local call, every result bit, no external outputs and preservation of data.
365. Proved every extracted option is present and the resulting frame exactly equals the predecessor input. The transfer remains a specification.

Blocks 335–365 · [cf7c4f7c](https://github.com/david-arruga/atl-lean-formalization/commit/cf7c4f7c848dc32ea4f0f5cc8ee04e573e9908f9). [SuccessorStep.call](ATL/Complexity/SuccessorStep.lean) saves and restores adjacent bits while reading a field. [GameStream.call](ATL/Complexity/GameStream.lean) builds compact results in order. [StrideLoop](ATL/Complexity/StrideLoop.lean) installs interior tags from the width. [DistanceStream](ATL/Complexity/DistanceStream.lean) obtains that width from the two boundaries of the initial-state index. [SuccessorStream](ATL/Complexity/SuccessorStream.lean) removes transient marks and returns to the first table entry in at most 21(N+2)³ ticks. [StreamTransfer.exactBits](ATL/Complexity/StreamTransfer.lean) checks every output option before extracting values.

366. Defined the physical reply layout with a stop at A, shifted answers at A+1 through A+E and a blank terminator at A+E+1.
367. Implemented the fixed finite-control carry which moves each optional answer without moving the data symbol below it.
368. Proved the exact forward and return paths and a 2E+3 tick call ending with the head at A.
369. Preserved either incoming Boolean answer through the same cleanup and proved that every saved component is clear.
370. Specialized the shift to SuccessorStream.output and composed both machines within 22(N+2)³ ticks.
371. Proved every shifted bit, the blank terminator, absence outside the strip and preservation of the word/report track at every integer cell. Checked a unique successor, all-false answers and the D=1 boundary E=B−A.

Blocks 366–371 · [ResponseShift](ATL/Complexity/ResponseShift.lean). The new machine changes only the optional answer component. In particular a terminator beyond the exclusive table end cannot overwrite the following row or formula because their data symbols remain pointwise equal. The [diagnostic](checks/ResponseShift.lean) exercises both returned answers and the one-bit maximal placement. Repeated destinations are retained because `stream_bit` is indexed by profile ordinal, not destination identity.

The reconciled follow-up at [6edef299](https://github.com/david-arruga/atl-lean-formalization/commit/6edef299a733add548fd39dfb1b255a49cf8c542) exposes the prepared stop and terminator directly through `replyCell`. Its regression places nonblank passive data in the projected terminator cell and proves that the projection is blank while the data survives. This strengthens the executed reply-track interface without claiming the still-open menu/mask construction or whole-alphabet simulation.

Lean 4.33.1 completed 503 clean build jobs with 13 existing linter warnings in unchanged files. Replay matched all 501 ATL modules including the import root, and the response-shift diagnostic replayed separately. `Audit.lean` passed 2,486 distinct axiom queries, including all 29 `ResponseShift` theorems. The direct dependency walk covered 15,014 roots and visited 20,407 declarations; it found only `propext`, `Classical.choice` and `Quot.sound`. Successor, predecessor, predecessor-transfer, root-emission and both validation regressions passed; the successor fixture includes repeated destinations. See [verification and experiments](PROGRESS.md#successor-stream-checkpoint).

372. [TrackProduct](ATL/Complexity/TrackProduct.lean). Proved a finite product representation, tick-preserving machine lifts and a restoring query overlay.
373. [MenuWindow](ATL/Complexity/MenuWindow.lean). Charged the two menu sweeps, including the one-cell head alignment.
374. [WindowAddress](ATL/Complexity/WindowAddress.lean). Located every menu bit in the original encoded row.
375. [StripView](ATL/Complexity/StripView.lean). Identified the guard, variable-length window, stop and blank-padded tail at every address.
376. [QueryView](ATL/Complexity/QueryView.lean). Proved equality of both projected query tracks with the translated local frame.
377. [QueryTransport](ATL/Complexity/QueryTransport.lean). Executed and restored the query on the product tape under a staged mask hypothesis.
378. [TransportMotion](ATL/Complexity/TransportMotion.lean). Proved generic live paths for interval scans and a single write.
379. [MaskShuttle](ATL/Complexity/MaskShuttle.lean). Defined the nine-state reverse shuttle and separated cursor pins from data.
380. [MaskTrip](ATL/Complexity/MaskTrip.lean). Proved each limb of a transfer round including a return past a potentially overlapping destination.
381. [MaskCopy](ATL/Complexity/MaskCopy.lean). Computed the exact round cost and proved the entire reverse copy, consuming both pins.
382. [StripErase](ATL/Complexity/StripErase.lean). Derived a joint cleanup sweep that rewinds to the stop.
383. [QueryCleanup](ATL/Complexity/QueryCleanup.lean). Erased both streams in exactly twice the maximum length plus three ticks.
384. [MaskSite](ATL/Complexity/MaskSite.lean). Read the actual mask bits for X, G and strong U from their encoded instruction.
385. [InstructionQuery](ATL/Complexity/InstructionQuery.lean). Executed mask transfer, the query and cleanup under mask endpoint pins.
386. [MaskBoundary](ATL/Complexity/MaskBoundary.lean). Located the first opcode boundary after the tag from the persistent index.
387. [PinEntry](ATL/Complexity/PinEntry.lean). Implemented pin placement and the rewind to the header.
388. [IndexedQuery](ATL/Complexity/IndexedQuery.lean). Removed the mask pin assumption and preserved the indexed stack pointwise.
389. [WordStage](ATL/Complexity/WordStage.lean). Copied the nonnegative word from the indexed component and restored the opcode head in exactly 2N+3 ticks.
390. [StagedPredecessor](ATL/Complexity/StagedPredecessor.lean). Connected the staged machine to semantic controllable predecessor and the required X vector component.

Blocks 372–390 · [a40b67db](https://github.com/david-arruga/atl-lean-formalization/commit/a40b67db9035885f713cbd292a91e3249ac3221f). One machine starts at the indexed operator, reads the original word, generates the stream, obtains the mask from the instruction, executes the local query and clears both streams on either answer. It exits at the first table field A within 49(N+2)³ ticks. For a report representing P the returned Boolean agrees with controllable predecessor for P. The persistent stack can be arbitrary. The X specialization uses the same report as the stack top. The workspace still contains a game copy, the report and row boundaries. See the [complete contract](docs/staged-predecessor.md).

Lean 4.33.1 completed 522 clean jobs, 520 module replays, 2,568 axiom queries and the direct dependency walk over 21,112 declarations. All 82 new theorems are included. The [verification record](PROGRESS.md#staged-predecessor-checkpoint) separates the 672 machine runs from universal proofs.

391. [ReportSource](ATL/Complexity/ReportSource.lean). Located each top-frame bit and its separator on an arbitrary occupied stack.
392. [ReportShuttle](ATL/Complexity/ReportShuttle.lean). Defined the right-to-left transfer control, independent cursor and target suffix.
393. [ReportEntry](ATL/Complexity/ReportEntry.lean). Located the stack top from the operator, crossed the report and turned at its separator.
394. [ReportTrip](ATL/Complexity/ReportTrip.lean). Proved each bit transfer, including the return to a source left of its destination.
395. [ReportLoop](ATL/Complexity/ReportLoop.lean). Summed the round costs and proved exact preparation and return to the opcode.
396. [StackReport](ATL/Complexity/StackReport.lean). Removed the adjacent-report hypothesis using the stack capacity bound.
397. [BoundaryBoard](ATL/Complexity/BoundaryBoard.lean). Projected word bits, row marks and opcode marks through the work components.
398. [BoundarySeek](ATL/Complexity/BoundarySeek.lean). Pinned the operator, found zero and read the three unary size headers.
399. [BoundaryPositions](ATL/Complexity/BoundaryPositions.lean). Identified the start index, table interval and first opcode after the rows.
400. [BoundaryWalk](ATL/Complexity/BoundaryWalk.lean). Implemented first-match scans that update a single auxiliary cell.
401. [BoundaryCall](ATL/Complexity/BoundaryCall.lean). Derived the two header pins and table markers in 2i+11 ticks from the menu boundaries.
402. [DirectoryCursor](ATL/Complexity/DirectoryCursor.lean). Implemented a cursor driven by a unary header.
403. [DirectoryRound](ATL/Complexity/DirectoryRound.lean). Advanced the cursor by a label or one positive unary menu and returned to the header.
404. [DirectoryLoop](ATL/Complexity/DirectoryLoop.lean). Bounded the complete counted traversal of either type of field.
405. [DirectoryBridge](ATL/Complexity/DirectoryBridge.lean). Installed the menu guard and stop with the operator cursor restored.
406. [DirectoryFields](ATL/Complexity/DirectoryFields.lean). Identified the encoded label and menu slices with the fields traversed by the cursor.
407. [DirectoryCall](ATL/Complexity/DirectoryCall.lean). Located both menu boundaries from a single selected row flag.
408. [ReportQuery](ATL/Complexity/ReportQuery.lean). Composed marker construction, report staging and predecessor evaluation.
409. [WorkReset](ATL/Complexity/WorkReset.lean). Cleared the entire work layer, preserving the indexed input.
410. [ReturnPins](ATL/Complexity/ReturnPins.lean). Saved and restored the selected row and operator on a separate finite component.
411. [RestoringQuery](ATL/Complexity/RestoringQuery.lean). Proved one predecessor query restores the full tape and head for both answers.
412. [RowSelect](ATL/Complexity/RowSelect.lean). Implemented a descending selector with a distinct exhaustion result.
413. [RowTraversal](ATL/Complexity/RowTraversal.lean). Proved last-row selection, predecessor selection and final flag removal with exact costs.

Blocks 391–413 · [2427986d](https://github.com/david-arruga/atl-lean-formalization/commit/2427986d9bf0b70788ffaa2cb16608f3c0c6e620). The machine starts at an indexed strategic operator i with a selected row, the source report at the stack top and the full stack within the formula capacity. In at most 63(N+2)³ ticks it returns the semantic predecessor bit for the represented set, the same head and the same tape. There is no separate report or mask input. Separate navigation controls install, move and remove the row flag. The [full interface](docs/restoring-query.md) specifies their contracts. The diagnostic sequences the calls externally.

Lean 4.33.1 completed 545 clean jobs, 543 module replays, 2,669 distinct axiom queries and the direct dependency walk over 22,008 declarations. The [verification record](PROGRESS.md#restoring-query-checkpoint) covers all 101 new theorems and distinguishes the finite tests from the universal proofs.

414. [RegionBuffer](ATL/Complexity/RegionBuffer.lean). Specified a separate result suffix aligned with the unchanged source.
415. [BufferTrip](ATL/Complexity/BufferTrip.lean). Reached the source from the opcode and returned using a pin.
416. [RegionPrepend](ATL/Complexity/RegionPrepend.lean). Prepended a Boolean at the first free cell from the right and restored the opcode head.
417. [RegionRound](ATL/Complexity/RegionRound.lean). Composed both answer writers with the row selector and charged the descending loop.
418. [RegionSweep](ATL/Complexity/RegionSweep.lean). Collected the full predecessor vector in ascending state order with all original data intact.
419. [RegionSwap](ATL/Complexity/RegionSwap.lean). Specified the transition from an old frame and full buffer to a new frame and blank buffer.
420. [RegionCommit](ATL/Complexity/RegionCommit.lean). Committed all q results with the stack tail and opcode restored.
421. [RegionNext](ATL/Complexity/RegionNext.lean). Proved a quartic physical predecessor call and its X specialization.
422. [RegionLift](ATL/Complexity/RegionLift.lean). Lifted existing indexed operations to the buffered alphabet.
423. [RegionBoot](ATL/Complexity/RegionBoot.lean). Converted raw input and returned to zero, including the empty word.
424. [RegionDriver](ATL/Complexity/RegionDriver.lean). Ran the reverse instruction driver on the widened representation.
425. [RegionDecision](ATL/Complexity/RegionDecision.lean). Combined boot, validation, indexing, execution and readout on all words under a local contract.
426. [RegionBranch](ATL/Complexity/RegionBranch.lean). Implemented a branch between controls of different sizes.
427. [RegionDispatch](ATL/Complexity/RegionDispatch.lean). Dispatched on a restored strategic tag in six ticks and lifted the Boolean fallback.
428. [RegionTime](ATL/Complexity/RegionTime.lean). Derived the polynomial membership criterion including conversion from raw binary input.
429. [NextDecision](ATL/Complexity/NextDecision.lean). Proved first halt, semantic correctness and membership in P for arbitrary Boolean and X nesting.
430. [FrozenTrack](ATL/Complexity/FrozenTrack.lean). Stored two frozen bits and one iteration mark per state on a new finite component.
431. [FrozenSweep](ATL/Complexity/FrozenSweep.lean). Implemented a bounded synchronized scan of the top frame or whole occupied stack.
432. [FrozenMap](ATL/Complexity/FrozenMap.lean). Updated corresponding cells of the active and frozen layers with an arbitrary exterior.
433. [FrozenGate](ATL/Complexity/FrozenGate.lean). Reduced both temporal recurrences to a predecessor call and a common Boolean update.
434. [FrozenClock](ATL/Complexity/FrozenClock.lean). Consumed the first fresh cell and detected the last iteration from its neighbor.
435. [FrozenLoop](ATL/Complexity/FrozenLoop.lean). Executed all q updates from an aligned seed and fresh layer.
436. [FrozenFinish](ATL/Complexity/FrozenFinish.lean). Proved local safety from a guard frame and strong until from aligned operands, with cleanup and a quintic bound.

Blocks 414–436 · [5bbac408](https://github.com/david-arruga/atl-lean-formalization/commit/5bbac4083d839025275a8b1730becde288210bff). [Region decision](docs/region-decision.md) preserves the old vector until every row has been queried. The X fragment has a sextic first-halt bound including malformed input. The separate temporal controls charge q physical rounds, return to the operator and erase the temporary layer in at most 100(N+2)⁵ ticks. Strong U still assumes both truth vectors aligned, the target on top and all q marks fresh.

Lean 4.33.1 completed 568 clean jobs, 566 module replays, 2,756 distinct axiom queries and a direct dependency walk over 22,742 declarations. The [verification record](PROGRESS.md#region-decision-checkpoint) covers the 87 new theorems and separate binary and temporal diagnostics.

437. [GuardProjection](ATL/Complexity/GuardProjection.lean). Contracted two reports by left projection, including the return to a strong U opcode.
438. [TargetFrame](ATL/Complexity/TargetFrame.lean). Reached the target frame and identified its addresses with the future contracted top.
439. [TargetSave](ATL/Complexity/TargetSave.lean). Saved only the target bits, preserving the active stack and opcode.
440. [UntilPrepare](ATL/Complexity/UntilPrepare.lean). Initialized the loop seed and both frozen operands in quadratic preparation time.
441. [UntilMachine](ATL/Complexity/UntilMachine.lean). Implemented strong U from two ordinary frames with full cleanup and a quintic bound.
442. [FullBoot](ATL/Complexity/FullBoot.lean). Converted the initial raw tape directly to the final alphabet.
443. [FullDriver](ATL/Complexity/FullDriver.lean). Executed the entire reversed program with all instructions supported.
444. [FullDispatch](ATL/Complexity/FullDispatch.lean). Charged the temporal tests and dispatched all six constructors.
445. [FullDecision](ATL/Complexity/FullDecision.lean). Proved first halt, semantic correctness and P membership on every binary word.
446. [ExplicitComplete](ATL/Complexity/ExplicitComplete.lean). Combined membership with the existing log-space reduction for exactly the same language.
447. [ProfileInverse](ATL/Complexity/ProfileInverse.lean). Inverted mixed-radix table order by quotient and remainder.
448. [ProposalRank](ATL/Complexity/ProposalRank.lean). Characterized agreement on a coalition by equality of projected ranks.
449. [ProposalFiber](ATL/Complexity/ProposalFiber.lean). Split every joint action bijectively into a proposal and a reply and counted each fiber.
450. [ProposalBlocks](ATL/Complexity/ProposalBlocks.lean). Assigned dense disjoint intervals with a verified inverse.
451. [ProposalMove](ATL/Complexity/ProposalMove.lean). Connected projected numbers to legal coalition moves and compatibility.
452. [DenseArena](ATL/Complexity/DenseArena.lean). Numbered all original and pending vertices bijectively and bounded their total by 2m.
453. [DenseEdges](ATL/Complexity/DenseEdges.lean). Relabelled the reference edge list in order, preserving all parallel occurrences.
454. [ActiveMenus](ATL/Complexity/ActiveMenus.lean). Omitted forced players while retaining mask addresses and the full row volume.
455. [RankStream](ATL/Complexity/RankStream.lean). Generated ranks by prefix traversal and proved a strict aggregate bound of twice the number of entries.
456. [RankPeak](ATL/Complexity/RankPeak.lean). Bounded every partial rank and the digit multiplication intermediate.
457. [RankOrder](ATL/Complexity/RankOrder.lean). Proved agreement with the full table order, including selected singleton menus.
458. [ProposalStream](ATL/Complexity/ProposalStream.lean). Verified sparse proposal counts, rank output length, order, peak and work.
459. [SparseArena](ATL/Complexity/SparseArena.lean). Built numeric edges on prepared rows and bounded aggregate visits and active digits.
460. [SparseOffsets](ATL/Complexity/SparseOffsets.lean). Showed that running offsets implement the state blocks and zip aligns responses.
461. [SparseEdges](ATL/Complexity/SparseEdges.lean). Proved exact numeric edge lists, length 2m and in-range endpoints.
462. [WorklistMap](ATL/Complexity/WorklistMap.lean). Transferred final attractor marks across graph renumberings without assuming identical queues.
463. [SparseGraph](ATL/Complexity/SparseGraph.lean). Recovered bounded graph endpoints from numeric output.
464. [SparseSolve](ATL/Complexity/SparseSolve.lean). Solved the emitted graph with original-state cutoff tests and bounded visits and pops.
465. [SparseTemporal](ATL/Complexity/SparseTemporal.lean). Proved all-state G and strong U by transport to the verified numbered solver.
466. [SparseNext](ATL/Complexity/SparseNext.lean). Materialized conjunctions before disjunctions for all-state strategic X.
467. [SparseEval](ATL/Complexity/SparseEval.lean). Proved semantic correctness and equality with the old evaluator at every state.
468. [OutgoingWork](ATL/Complexity/OutgoingWork.lean). Bounded outgoing scans using the transposed edge occurrence list.
469. [SparseWork](ATL/Complexity/SparseWork.lean). Proved a 14mℓ bound on selected events for the complete formula tree.

Blocks 437–469 · [d9920c7c](https://github.com/david-arruga/atl-lean-formalization/commit/d9920c7c18c2f9d3f90a66d9e9403b1a92e1a3ec). [FullDecision.decides](ATL/Complexity/FullDecision.lean) proves first halt in at most 163434(N+2)⁶ ticks on every word. The full machine handles arbitrary nesting and rejects malformed words. The [classification](docs/explicit-completeness.md) uses exactly the acceptance language in the earlier hardness proof. A separate [sparse evaluator](docs/sparse-regions.md) implements source-indexed proposal ranks, a shared result per occurrence and all-state counter solves. The event bound alone does not establish MC-005.

Lean 4.33.1 completed 601 clean jobs, 599 module replays, 2,894 distinct axiom queries and a direct dependency walk over 23,562 declarations. The [verification record](PROGRESS.md#explicit-completeness-checkpoint) covers 138 new library theorems, two separate diagnostic proofs and the experimental runs.

470. [SharedTable](ATL/Complexity/SharedTable.lean). Separated dense word arrays from the function-valued game specification and proved successor addressing.
471. [GuardedRead](ATL/Complexity/GuardedRead.lean). Redirected individual successor reads at false guards without losing repeated entries.
472. [SharedArena](ATL/Complexity/SharedArena.lean). Emitted the same two edge lists, limit and work fields as preparation on the stopped game.
473. [SharedGraph](ATL/Complexity/SharedGraph.lean). Used the emitted limit for X and temporal calls, with explicit capacity and endpoint conditions.
474. [SharedEval](ATL/Complexity/SharedEval.lean). Proved that the shared-table evaluator agrees with sparse evaluation for every formula.
475. [IndexMemory](ATL/Complexity/IndexMemory.lean). Specified head, degree, item and link banks and proved preservation under a fresh insertion.
476. [IndexBuild](ATL/Complexity/IndexBuild.lean). Built both adjacency directions with exact ordered lists from arbitrary initial storage.
477. [WordPath](ATL/Complexity/WordPath.lean). Defined bounded indexed paths, their first-halt property and early exit under fuel.
478. [IndexKernel](ATL/Complexity/IndexKernel.lean). Defined a fixed-control index builder with one access at most per tick.
479. [IndexRun](ATL/Complexity/IndexRun.lean). Charged resets, individual insertions and the terminal test.
480. [EndpointBanks](ATL/Complexity/EndpointBanks.lean). Specified reversed occurrence slots and the exchange of endpoint banks.
481. [IndexPasses](ATL/Complexity/IndexPasses.lean). Proved two complete index calls with address checks and exact times.
482. [IndexScan](ATL/Complexity/IndexScan.lean). Enumerated every row including its degree, null test and all repeated occurrences.
483. [PendingStack](ATL/Complexity/PendingStack.lean). Reserved and filled a stack segment in reference order, with exact pending decrements.
484. [CounterKernel](ATL/Complexity/CounterKernel.lean). Defined the counter program with fixed-size blocks and explicit operand bounds.
485. [CounterDelivery](ATL/Complexity/CounterDelivery.lean). Charged the full incoming traversal and its termination test.
486. [CounterMirror](ATL/Complexity/CounterMirror.lean). Linked the banks to exact reference counters and both ownership rules.
487. [CounterBoot](ATL/Complexity/CounterBoot.lean). Initialized the counters and stack in the order of the numbered vertices.
488. [CounterStep](ATL/Complexity/CounterStep.lean). Bounded the reserved segment and proved the skip and expansion branches.
489. [CounterTrace](ATL/Complexity/CounterTrace.lean). Simulated the reference attractor with a potential for all remaining notifications and pops.
490. [CounterSolve](ATL/Complexity/CounterSolve.lean). Proved bounded termination and equality of final marks for arbitrary edge lists.
491. [WordSolve](ATL/Complexity/WordSolve.lean). Composed both index builds with the counter program starting from endpoint banks.
492. [WordRegion](ATL/Complexity/WordRegion.lean). Linked emitted numeric arrays to bounded indices and projected the original-state marks.
493. [WordFold](ATL/Complexity/WordFold.lean). Reduced a linked row with an accumulator, stopping at its actual null link.
494. [WordNext](ATL/Complexity/WordNext.lean). Stored one conjunction per vertex before computing original-state X disjunctions.
495. [WordEval](ATL/Complexity/WordEval.lean). Proved all-state semantic correctness with the new graph programs.
496. [GraphBudget](ATL/Complexity/GraphBudget.lean). Charged both outgoing scans and one forward build for X.
497. [TableBudget](ATL/Complexity/TableBudget.lean). Specialized address and transition bounds to every guard and coalition.
498. [DirectoryScan](ATL/Complexity/DirectoryScan.lean). Scanned dense menus by absolute index, counting qk tests and sharing the other arrays.
499. [SharedSchedule](ATL/Complexity/SharedSchedule.lean). Compiled one instruction per occurrence, with a stack invariant for every prefix.
500. [SharedCosts](ATL/Complexity/SharedCosts.lean). Bounded selected setup, scheduling, result and graph charges together by qk+74mℓ.

Blocks 470–500 · [c7a4ae92](https://github.com/david-arruga/atl-lean-formalization/commit/c7a4ae9288ad437814ff5ea07e8dc95ebb2f6fd1). [Indexed graph programs](docs/indexed-graph.md) share the table, build linked adjacency and use a bounded pending stack. For V vertices and E edge occurrences, a directional index takes 3V+11E+2 transitions. Both indices and the counter solve together take at most 9V+24E+6 transitions in the mixed block model, starting with the endpoint banks available. The [combined charge](ATL/Complexity/SharedCosts.lean) is at most qk+74mℓ. It excludes the full cost of producing the endpoint banks and integrating formula and input storage.

Lean 4.33.1 completed 632 clean jobs, 630 module replays, 2,992 distinct axiom queries and the direct walk over 24,747 declarations. The [verification record](PROGRESS.md#indexed-graph-checkpoint) covers 98 new theorems, five diagnostics and the limit encountered when converting a decoded 64-player game.

501. [EndpointSlice](ATL/Complexity/EndpointSlice.lean). Related a descending slice to the bounded graph input convention.
502. [EndpointPair](ATL/Complexity/EndpointPair.lean). Interleaved high and low slots while preserving earlier writes in both halves.
503. [EndpointLeaf](ATL/Complexity/EndpointLeaf.lean). Proved that a leaf consumes one successor position and writes one pair of edges, including redirected responses.
504. [PrefixMachine](ATL/Complexity/PrefixMachine.lean). Implemented explicit prefix frames and bounded the recursive cost by the visit count.
505. [PrefixTrace](ATL/Complexity/PrefixTrace.lean). Proved legal traversal in rank order and restoration of all higher frames.
506. [PrefixWidth](ATL/Complexity/PrefixWidth.lean). Computed the selected proposal width in one indexed pass over the active digits.
507. [PrefixRow](ATL/Complexity/PrefixRow.lean). Established a terminating row path with no executable list of ranks.
508. [EndpointDirectory](ATL/Complexity/EndpointDirectory.lean). Connected reversed per-state directories and absolute mask addresses to bounded machine inputs.
509. [EndpointMachine](ATL/Complexity/EndpointMachine.lean). Embedded the width and traversal paths in a single row controller.
510. [EndpointStep](ATL/Complexity/EndpointStep.lean). Bounded the complete row call by ten times the profile count.
511. [EndpointRows](ATL/Complexity/EndpointRows.lean). Composed rows using the remaining count and running proposal offset.
512. [EndpointWriter](ATL/Complexity/EndpointWriter.lean). Proved the direct writer stops within 10m+1 transitions and satisfies the endpoint contract.
513. [EndpointRegion](ATL/Complexity/EndpointRegion.lean). Connected the written banks to X and both attractor polarities with arbitrary old contents.
514. [EndpointSchedule](ATL/Complexity/EndpointSchedule.lean). Recovered the full sparse vector under the child-before-parent schedule.
515. [DenseMachine](ATL/Complexity/DenseMachine.lean). Implemented descending dense menu scans and retained only active entries.
516. [DenseTrace](ATL/Complexity/DenseTrace.lean). Counted both controller transitions per row and the final dispatch.
517. [DenseSetup](ATL/Complexity/DenseSetup.lean). Recovered m and the packed directories from indexed arrays in q(k+2)+1 transitions.
518. [RegionBank](ATL/Complexity/RegionBank.lean). Verified a q-step copy into a fresh row with all other slots preserved.
519. [RegionStack](ATL/Complexity/RegionStack.lean). Established a stack of references to completed rows.
520. [RegionInstruction](ATL/Complexity/RegionInstruction.lean). Proved operand availability and agreement of each bit-producing instruction.
521. [RegionProgram](ATL/Complexity/RegionProgram.lean). Indexed the code array and bounded the live row references along a successful schedule.
522. [RegionRoot](ATL/Complexity/RegionRoot.lean). Recovered the semantic vector from the final row in arbitrary initial storage.
523. [RegionAddress](ATL/Complexity/RegionAddress.lean). Bounded flat child addresses and the stack slot used by a push.
524. [RegionHistory](ATL/Complexity/RegionHistory.lean). Proved that every written result word is a canonical bit, including popped rows.
525. [RegionCharge](ATL/Complexity/RegionCharge.lean). Bounded the selected charges along actual scheduler states, leaving primitive operation costs open.

Blocks 501–525 · [a4e2d958](https://github.com/david-arruga/atl-lean-formalization/commit/a4e2d9582ba928f96443db99d86c0aced2277b53). [Direct endpoint production](docs/direct-endpoints.md) takes at most 10m+1 writer transitions per temporal call. The dense scan recovers m from stored array lengths in q(k+2)+1 transitions. All ℓ scheduler steps have valid operands and the final vector agrees at every state. The charge qk+3q+1+85mℓ includes graph allowances, copies and dispatches. It assumes indexed input and mixes blocks of different sizes.

Lean 4.33.1 completed 657 clean jobs, 655 module replays, 3,061 distinct axiom queries and the direct walk over 25,841 declarations. The [verification record](PROGRESS.md#direct-writer-checkpoint) covers 69 new theorems and three diagnostics.

526. [WordISA](ATL/Complexity/WordISA.lean). Specified a register machine with single-word transfers and proved register bounds along legal paths.
527. [NextCode](ATL/Complexity/NextCode.lean). Gave finite instruction code from X entry to the final stack write.
528. [IndexSimulation](ATL/Complexity/IndexSimulation.lean). Simulated each live forward-index transition in at most two instructions.
529. [IndexLift](ATL/Complexity/IndexLift.lean). Lifted complete index traces while retaining the two base registers.
530. [NextOperand](ATL/Complexity/NextOperand.lean). Charged child lookup, the original-state cutoff and reads from the conjunction bank.
531. [FoldSimulation](ATL/Complexity/FoldSimulation.lean). Expanded a live-link reduction into at most seven instructions.
532. [FoldLift](ATL/Complexity/FoldLift.lean). Preserved row and base registers across each complete fold.
533. [NextPass](ATL/Complexity/NextPass.lean). Separated the read and write banks for each sweep.
534. [NextRow](ATL/Complexity/NextRow.lean). Included row entry, the result store and the counter increment.
535. [NextSweep](ATL/Complexity/NextSweep.lean). Stored the ordered result interval and preserved every outside slot.
536. [NextPassBound](ATL/Complexity/NextPassBound.lean). Bounded a pass over r distinct sources by 7E+18r+2 instructions.
537. [NextVectors](ATL/Complexity/NextVectors.lean). Linked the two passes through a bank of canonical conjunction bits.
538. [NextCall](ATL/Complexity/NextCall.lean). Charged stack lookup, address multiplication and return.
539. [NextExecution](ATL/Complexity/NextExecution.lean). Bounded the complete X call after endpoint production by 24V+36E+18q+18 instructions.
540. [NextResult](ATL/Complexity/NextResult.lean). Established exact equality of reference and bit banks with the stack operation.
541. [NextInterface](ATL/Complexity/NextInterface.lean). Connected live child rows to machine inputs and derived the 138m+18 instruction allowance.
542. [NextDispatch](ATL/Complexity/NextDispatch.lean). Discharged the endpoint hypotheses using the direct writer at each scheduled X.
543. [PathEmbedding](ATL/Complexity/PathEmbedding.lean). Lifted local paths to caller states while preserving all legal transitions.
544. [NextScheduler](ATL/Complexity/NextScheduler.lean). Expanded the X branch of the indexed scheduler.
545. [NextTransfer](ATL/Complexity/NextTransfer.lean). Charged writer entry and both returns while preserving the previous result.
546. [NextExpansion](ATL/Complexity/NextExpansion.lean). Simulated the full schedule with actual X calls under arbitrary nesting.
547. [NextRoot](ATL/Complexity/NextRoot.lean). Recovered the all-state vector and canonical memory after the expanded schedule.
548. [RootCopy](ATL/Complexity/RootCopy.lean). Implemented an indexed copy of the final live row.
549. [RootProjection](ATL/Complexity/RootProjection.lean). Proved the exact 5q+4 projection cost and preservation beyond the output.
550. [NextDriver](ATL/Complexity/NextDriver.lean). Linked setup, the expanded schedule and projection in one transition system.
551. [NextDriverPath](ATL/Complexity/NextDriverPath.lean). Bounded the mixed path and proved successful exit at the projection halt.
552. [NextAnswer](ATL/Complexity/NextAnswer.lean). Proved first halt and satisfaction from the stored output at every adequate clock.

Blocks 526–552 · [0e361aef](https://github.com/david-arruga/atl-lean-formalization/commit/0e361aefd7dbc92c576e8d918ee580456acda1c2). The [strategic X program](docs/strategic-next.md) uses at most 138m+18 instructions after endpoint production. Root readout costs exactly 5q+4. The full driver takes at most qk+7q+8+(148m+22)ℓ mixed transitions. This assumes indexed tables and child-before-parent code. In particular G and U still occupy one macro step each.

Lean 4.33.1 completed 684 clean jobs, 682 module replays, 3,122 distinct axiom queries and the direct walk over 27,002 declarations. The [verification record](PROGRESS.md#strategic-x-checkpoint) covers 61 new theorems and five diagnostics.

553. [IndexReturn](ATL/Complexity/IndexReturn.lean). Isolated the existing index code at its return label without changing the X proof.
554. [DualPass](ATL/Complexity/DualPass.lean). Switched endpoint orientation and carried the inactive adjacency bank across each call.
555. [DualLayout](ATL/Complexity/DualLayout.lean). Recovered both exact ordered indices from arbitrary scratch contents within 12V+44E+12 ticks.
556. [WorkCode](ATL/Complexity/WorkCode.lean). Allocated counter ports and specified finite control for seeding, pops and notifications.
557. [WorkSeed](ATL/Complexity/WorkSeed.lean). Expanded seeding, live deliveries and full-row reservation into instructions.
558. [WorkChoice](ATL/Complexity/WorkChoice.lean). Connected the two pending-count tests with the abstract owner criterion.
559. [WorkTarget](ATL/Complexity/WorkTarget.lean). Charged the child address and bit load on original vertices only.
560. [WorkDecision](ATL/Complexity/WorkDecision.lean). Skipped repeated marks and routed unmarked vertices through the target and owner tests.
561. [WorkPop](ATL/Complexity/WorkPop.lean). Simulated a complete nonempty pop within seventeen instructions.
562. [WorkSimulation](ATL/Complexity/WorkSimulation.lean). Lifted every bounded counter path to the common instruction set.
563. [WorkCanonical](ATL/Complexity/WorkCanonical.lean). Preserved canonical mark words from the explicitly initialised suffix.
564. [WorkFinish](ATL/Complexity/WorkFinish.lean). Bounded the entire worklist and identified every final mark.
565. [TemporalPorts](ATL/Complexity/TemporalPorts.lean). Resolved stack operands and fresh result offsets for G and strong U.
566. [TemporalCopy](ATL/Complexity/TemporalCopy.lean). Projected each original mark in six instructions, complementing only for safety.
567. [TemporalStore](ATL/Complexity/TemporalStore.lean). Proved exact equality of reference and bit banks after returning the result.
568. [TemporalCPU](ATL/Complexity/TemporalCPU.lean). Composed operand, dual index, worklist and result phases with explicit transfers.
569. [TemporalPath](ATL/Complexity/TemporalPath.lean). Bounded the temporal call from endpoints by 63V+78E+6q+58 ticks.
570. [TemporalReference](ATL/Complexity/TemporalReference.lean). Related projected marks to the reference solver independently of old work contents.
571. [TemporalInterface](ATL/Complexity/TemporalInterface.lean). Discharged child-address and canonical-bit obligations from the live stack.
572. [TemporalDispatch](ATL/Complexity/TemporalDispatch.lean). Connected both objectives to the writer and obtained the 288m+58 bound.
573. [StrategicJob](ATL/Complexity/StrategicJob.lean). Unified X, G and strong U behind one typed subroutine interface.
574. [BooleanCode](ATL/Complexity/BooleanCode.lean). Provided word instructions for labels, negation, disjunction and reference updates.
575. [BooleanEntry](ATL/Complexity/BooleanEntry.lean). Resolved live child offsets once per Boolean instruction.
576. [BooleanPoint](ATL/Complexity/BooleanPoint.lean). Verified each pointwise Boolean computation and label lookup.
577. [BooleanRow](ATL/Complexity/BooleanRow.lean). Preserved both child regions throughout the fresh-row loop.
578. [BooleanReturn](ATL/Complexity/BooleanReturn.lean). Bounded the complete local call by 9q+11 instructions.
579. [BooleanDispatch](ATL/Complexity/BooleanDispatch.lean). Connected the indexed label view and Boolean results to the stack semantics.
580. [StrategicScheduler](ATL/Complexity/StrategicScheduler.lean). Dispatched all six constructors to explicit subprograms.
581. [StrategicTransfer](ATL/Complexity/StrategicTransfer.lean). Composed writer and solver with both transfer steps at every strategic instruction.
582. [StrategicExpansion](ATL/Complexity/StrategicExpansion.lean). Simulated the full schedule while preserving the original stack memory at each return.
583. [StrategicRoot](ATL/Complexity/StrategicRoot.lean). Recovered the all-state vector and canonical bits for arbitrary temporal nesting.
584. [EvalPipeline](ATL/Complexity/EvalPipeline.lean). Factored the controller between indexed preparation, execution and projection.
585. [StrategicPath](ATL/Complexity/StrategicPath.lean). Proved a mixed path bound from the first dense scan to the output halt.
586. [StrategicAnswer](ATL/Complexity/StrategicAnswer.lean). Connected first halt and the complete output bank to satisfaction at every adequate clock.

Blocks 553–586 · [9462b91a](https://github.com/david-arruga/atl-lean-formalization/commit/9462b91af4a4721f39f6933929c7b5720177f460). [Dual indices and temporal worklists](docs/strategic-worklist.md) cost at most 288m+58 ticks after endpoint production. The label and Boolean branches cost at most 9q+11 each, given indexed ports. All six constructors now execute through word programs. The overall qk+7q+8+(298m+62)ℓ bound counts mixed transitions. Setup and the endpoint writer still take block steps.

Lean 4.33.1 completed 718 clean jobs, 716 module replays, 3,189 distinct axiom queries and the direct walk over 28,187 declarations. The [verification record](PROGRESS.md#strategic-worklist-checkpoint) covers 67 new theorems and five diagnostics.

587. [WalkCode](ATL/Complexity/WalkCode.lean). Specified a finite prefix program and two independent frame banks.
588. [WalkLeaf](ATL/Complexity/WalkLeaf.lean). Proved the ten-instruction leaf and exact effects at both endpoint addresses.
589. [WalkReturn](ATL/Complexity/WalkReturn.lean). Restored the parent frame on return and stopped at the root.
590. [WalkBranch](ATL/Complexity/WalkBranch.lean). Advanced one digit with two frame stores and a conditional mixed-radix update.
591. [WalkTrace](ATL/Complexity/WalkTrace.lean). Simulated each live prefix transition in at most eleven instructions.
592. [WidthCode](ATL/Complexity/WidthCode.lean). Scanned active player and mask ports to compute proposal width.
593. [GuardCode](ATL/Complexity/GuardCode.lean). Resolved the U guard through the live stack slot and the flat truth bank.
594. [RowExit](ATL/Complexity/RowExit.lean). Advanced the source and free vertex in two arithmetic instructions.
595. [RowWriter](ATL/Complexity/RowWriter.lean). Passed dirty frame banks from one source row to the next.
596. [RowCalls](ATL/Complexity/RowCalls.lean). Embedded four word programs into a common row controller.
597. [RowPrograms](ATL/Complexity/RowPrograms.lean). Bounded width and traversal including the terminal tests.
598. [RowStep](ATL/Complexity/RowStep.lean). Composed one row within 108 ticks per profile including handoffs.
599. [RowTrace](ATL/Complexity/RowTrace.lean). Recovered the full ordered endpoint banks within 108m+1 ticks.
600. [IndexedScheduler](ATL/Complexity/IndexedScheduler.lean). Connected the row controller to all three strategic modes.
601. [IndexedTransfer](ATL/Complexity/IndexedTransfer.lean). Discharged guard and graph requirements at every strategic return.
602. [IndexedExpansion](ATL/Complexity/IndexedExpansion.lean). Simulated the postorder program with the same full stack memory.
603. [IndexedRoot](ATL/Complexity/IndexedRoot.lean). Reached a single semantic region with canonical completed rows.
604. [IndexedPath](ATL/Complexity/IndexedPath.lean). Combined setup, indexed calls and projection for arbitrary nesting.
605. [IndexedAnswer](ATL/Complexity/IndexedAnswer.lean). Proved first halt within budget, agreement and statewise satisfaction.
606. [WalkTraffic](ATL/Complexity/WalkTraffic.lean). Counted endpoint stores and successor loads at each instruction.
607. [RowTraffic](ATL/Complexity/RowTraffic.lean). Proved exact transfer totals at the first halt of a row traversal.
608. [IndexedBounds](ATL/Complexity/IndexedBounds.lean). Isolated the compulsory dense scan and derived a fixed-signature clock.

Blocks 587–608 · [a7a98f47](https://github.com/david-arruga/atl-lean-formalization/commit/a7a98f4732ebea0217ca7d93f7f269b37ca9cb3b). [Indexed writer](docs/indexed-writer.md). A row of volume v executes exactly 4v endpoint stores and v or zero successor reads. The complete writer costs at most 108m+1 ticks. The integrated driver has first halt between q(k+2)+1 and qk+473mN, where N counts decoded formula nodes. This uses indexed views, prepared formula code, disjoint banks, available storage, bounded word arithmetic and mixed controller transitions.

Lean 4.33.1 completed 740 clean jobs, 738 module replays, 3,229 distinct axiom queries and the independent walk over 29,100 declarations. The [verification record](PROGRESS.md#indexed-writer-checkpoint) covers 40 new theorems and five diagnostics.

609. [MenuBanks](ATL/Complexity/MenuBanks.lean). Specified a two-bank overlay with untouched cells beyond the live prefix.
610. [MenuCode](ATL/Complexity/MenuCode.lean). Defined a descending menu scan with one stored length read at exit.
611. [MenuStep](ATL/Complexity/MenuStep.lean). Proved the four-instruction skip and seven-instruction active branch.
612. [MenuRow](ATL/Complexity/MenuRow.lean). Counted the first-halt path for an arbitrary row with dirty banks.
613. [MenuController](ATL/Complexity/MenuController.lean). Published row handles without disturbing earlier or later source rows.
614. [MenuTrace](ATL/Complexity/MenuTrace.lean). Summed legal row paths with one final dispatch test.
615. [MenuSetup](ATL/Complexity/MenuSetup.lean). Recovered the exact transition total and every reversed directory.
616. [MenuPorts](ATL/Complexity/MenuPorts.lean). Identified both raw word ports with the previous specification.
617. [MenuReader](ATL/Complexity/MenuReader.lean). Bound the width and walk programs directly to the new banks.
618. [MenuSchedule](ATL/Complexity/MenuSchedule.lean). Simulated every schedule tick under the directory agreement invariant.
619. [MenuPipeline](ATL/Complexity/MenuPipeline.lean). Joined preparation, formula execution and root projection.
620. [MenuComparison](ATL/Complexity/MenuComparison.lean). Coupled the old and new schedules with identical suffix duration and output.
621. [MenuVolume](ATL/Complexity/MenuVolume.lean). Counted active entries and bounded their total by m−q.
622. [MenuClock](ATL/Complexity/MenuClock.lean). Proved the exact first-halt difference and the dense clock bounds.
623. [MenuAnswer](ATL/Complexity/MenuAnswer.lean). Recovered statewise satisfaction at every adequate dense clock.
624. [MenuForced](ATL/Complexity/MenuForced.lean). Constructed an arbitrary family of forced menus, loops and negation depths.
625. [MenuSeparation](ATL/Complexity/MenuSeparation.lean). Excluded a player-independent multiple of mN for this dense scan.
626. [MenuSize](ATL/Complexity/MenuSize.lean). Related the mixed clock to the actual sum of encoded game row lengths.
627. [MenuCache](ATL/Complexity/MenuCache.lean). Built a reusable directory before choosing the query formula.
628. [MenuQuery](ATL/Complexity/MenuQuery.lean). Bound a prepared query independently of k and of the stale menu field.
629. [MenuReuse](ATL/Complexity/MenuReuse.lean). Proved a single valid cache sufficient for all formulas on the source game.
630. [MenuMeter](ATL/Complexity/MenuMeter.lean). Measured the actual live ticks of the setup and each query.
631. [MenuBatch](ATL/Complexity/MenuBatch.lean). Summed the first-halt costs of independent calls with one preparation.
632. [MenuTraffic](ATL/Complexity/MenuTraffic.lean). Derived exact menu loads and directory stores from executed opcodes.

Blocks 609–632 · [2f3b509b](https://github.com/david-arruga/atl-lean-formalization/commit/2f3b509bd4fbf3e690f9baa5766a5db7c199ecee). [Menu preparation](docs/menu-preparation.md). The dense scan uses q(4k+6)+3A+1 ticks for A active entries across the game. A single prepared directory then supports every formula at a cost of at most 469mN ticks per query. [MenuBatch.shared](ATL/Complexity/MenuBatch.lean) separates setup from the sum of actual first-halt times. The lower-bound family concerns the unconditional dense scan. The model still assumes compiled formula code, indexed views, separate available banks and constant-time bounded arithmetic. Controller ticks remain mixed.

Lean 4.33.1 completed 764 clean jobs, 762 module replays, 3,299 distinct axiom queries and the independent walk over 29,936 declarations. The [verification record](PROGRESS.md#menu-preparation-checkpoint) covers 70 new theorems and five diagnostics.

633. [PrefixImage](ATL/Complexity/PrefixImage.lean). Specified constructor tags, scalar payloads, referenced mask rows and reverse addressing.
634. [MaskWords](ATL/Complexity/MaskWords.lean). Copied a mask in exactly four instructions per player plus a terminal test.
635. [PrefixStore](ATL/Complexity/PrefixStore.lean). Installed the two scalar fields and advanced the free address.
636. [PrefixAppend](ATL/Complexity/PrefixAppend.lean). Preserved external cells and identified every live occurrence.
637. [PrefixBuilder](ATL/Complexity/PrefixBuilder.lean). Linked scalar emission and explicit mask copying on a prefix stream.
638. [PrefixBuildTrace](ATL/Complexity/PrefixBuildTrace.lean). Proved the exact construction time in nodes and strategic occurrences.
639. [PrefixCompile](ATL/Complexity/PrefixCompile.lean). Connected the program to RegionRoot and the binary instruction parser.
640. [PrefixUntil](ATL/Complexity/PrefixUntil.lean). Identified the guard above the goal after executing both children of U.
641. [PrefixFetch](ATL/Complexity/PrefixFetch.lean). Tested the end before two address subtractions and two word loads.
642. [FetchControl](ATL/Complexity/FetchControl.lean). Dispatched on fetched tags and bound masks by reference.
643. [FetchMachine](ATL/Complexity/FetchMachine.lean). Integrated the fetch program with the raw game directory.
644. [FetchStep](ATL/Complexity/FetchStep.lean). Proved successful and exhausted fetch paths against the previous controller.
645. [FetchTrace](ATL/Complexity/FetchTrace.lean). Charged the exact increase using a potential on scheduler states.
646. [FetchDriver](ATL/Complexity/FetchDriver.lean). Composed indexed fetch, game preparation and projection.
647. [FetchQuery](ATL/Complexity/FetchQuery.lean). Coupled the prepared programs with a common final register file and output.
648. [FetchAnswer](ATL/Complexity/FetchAnswer.lean). Recovered satisfaction for any valid prepared image and game cache.
649. [FetchDense](ATL/Complexity/FetchDense.lean). Proved the dense path and its clock from a valid image.
650. [TreeStream](ATL/Complexity/TreeStream.lean). Related a frontier of subtree handles to the remaining constructor order.
651. [TreeBuilder](ATL/Complexity/TreeBuilder.lean). Emitted a prefix image directly from the syntax tree.
652. [TreeCompile](ATL/Complexity/TreeCompile.lean). Transferred the stream trace and exact halt time to tree compilation.
653. [TreeCost](ATL/Complexity/TreeCost.lean). Counted the payload bits and bounded compilation in that size.
654. [TreeDriver](ATL/Complexity/TreeDriver.lean). Combined compilation and evaluation under one external clock.
655. [TreePath](ATL/Complexity/TreePath.lean). Composed the compiler with both dense and prepared calls.
656. [TreeAnswer](ATL/Complexity/TreeAnswer.lean). Recovered the full region and satisfaction with explicit formula costs.
657. [TreeSeparation](ATL/Complexity/TreeSeparation.lean). Separated mask copying from the cost of a prepared query.
658. [MaskTraffic](ATL/Complexity/MaskTraffic.lean). Proved exactly k source loads and k mask stores per copy.
659. [TreeMeasured](ATL/Complexity/TreeMeasured.lean). Compared first halts and gave an encoded-size clock for the tree driver.

Blocks 633–659 · [22a54b27](https://github.com/david-arruga/atl-lean-formalization/commit/22a54b278845cdf95b197dad5c3fe0bcaaf818f8). [Formula compilation and fetch](docs/formula-fetch.md). Compilation takes exactly 5N+(4k+2)t+1 ticks for N nodes and t strategic occurrences. A prepared game and image support a query within 477mN ticks. From a syntax tree with L payload bits the clock is 4L+2+477mN on a prepared game, or 4L+2+4qk+485mN on a dense game. The controller assumes indexed views, reserved banks, subtree handles and constant-time bounded word arithmetic. The separation result concerns this mask-copying policy.

Lean 4.33.1 completed 791 clean jobs, 789 module replays, 3,374 distinct axiom queries and the independent walk over 31,112 declarations. The [verification record](PROGRESS.md#formula-fetch-checkpoint) covers 75 new theorems and five diagnostics.

660. [LabelBank](ATL/Complexity/LabelBank.lean). Proved address range, inverse, injectivity, and the exterior frame.
661. [LabelCode](ATL/Complexity/LabelCode.lean). Defined explicit multiply, add and key load instructions.
662. [LabelStep](ATL/Complexity/LabelStep.lean). Verified the address and load step under the live operand contract.
663. [LabelLoop](ATL/Complexity/LabelLoop.lean). Lifted region writes through the point loop.
664. [LabelReturn](ATL/Complexity/LabelReturn.lean). Proved both exact point clocks and the full stack push.
665. [LabelCall](ATL/Complexity/LabelCall.lean). Instantiated the two point paths for a fetched identifier.
666. [LabelSchedule](ATL/Complexity/LabelSchedule.lean). Intercepted atom dispatch before column selection.
667. [LabelPhase](ATL/Complexity/LabelPhase.lean). Ordered fetch, read and body phases.
668. [LabelFetch](ATL/Complexity/LabelFetch.lean). Lifted the shared fetch prefix.
669. [LabelAtom](ATL/Complexity/LabelAtom.lean). Related the old and flat atom calls.
670. [LabelBody](ATL/Complexity/LabelBody.lean). Preserved other bodies without a second interception.
671. [LabelExpansion](ATL/Complexity/LabelExpansion.lean). Paired one expansion with its atom surcharge.
672. [LabelCount](ATL/Complexity/LabelCount.lean). Summed over occurrences in the reversed program.
673. [LabelDriver](ATL/Complexity/LabelDriver.lean). Embedded the new schedule and preserved setup and projection.
674. [LabelRoot](ATL/Complexity/LabelRoot.lean). Related terminating root evaluations.
675. [LabelQuery](ATL/Complexity/LabelQuery.lean). Compared first halts from a prepared image.
676. [LabelTree](ATL/Complexity/LabelTree.lean). Composed tree compilation and flat evaluation.
677. [LabelSuffix](ATL/Complexity/LabelSuffix.lean). Paired both entry modes after compilation.
678. [LabelTime](ATL/Complexity/LabelTime.lean). Compared first halts from the same syntax tree and scratch.
679. [LabelAnswer](ATL/Complexity/LabelAnswer.lean). Recovered satisfaction for dense and reusable prepared calls.
680. [LabelTraffic](ATL/Complexity/LabelTraffic.lean). Counted exactly q decoded key loads in a flat atom call.
681. [LabelPackRow](ATL/Complexity/LabelPackRow.lean). Copied a row while maintaining the destination prefix.
682. [LabelPack](ATL/Complexity/LabelPack.lean). Charged row dispatch and return.
683. [LabelConvert](ATL/Complexity/LabelConvert.lean). Established the conversion clock and frame for all dimensions.
684. [LabelBoot](ATL/Complexity/LabelBoot.lean). Combined conversion and evaluation with a single clock.
685. [LabelBootPath](ATL/Complexity/LabelBootPath.lean). Proved the first-halt difference including handoff.
686. [LabelBootAnswer](ATL/Complexity/LabelBootAnswer.lean). Derived the dense semantic clock from arbitrary conversion scratch.
687. [TreeFrontier](ATL/Complexity/TreeFrontier.lean). Bounded the pending list by ⌊(N+1)/2⌋ at every compiler tick.
688. [TreeFrontierSharp](ATL/Complexity/TreeFrontierSharp.lean). Constructed an attaining tree for every positive N and any signature with an atom.

Blocks 660–688 · [c1c217a5](https://github.com/david-arruga/atl-lean-formalization/commit/c1c217a5d1a35ecf6b0a1a4d6d1cc538fba03d5e). [Flat labels](docs/label-addressing.md). The point program issues exactly q key loads. With A atom occurrences, flat addressing adds 2qA ticks to first halt while preserving the previous sufficient tree clocks. Optional conversion from nested vectors and handoff add 5qp+3q+2 ticks. The compiler needs at most ⌊(N+1)/2⌋ pending subtree references and this bound is attained. The mixed model assumes indexed banks and constant-time bounded multiplication.

Lean 4.33.1 completed 820 clean jobs, 818 module replays, 3,443 distinct axiom queries and the independent walk over 32,231 declarations. The [verification record](PROGRESS.md#label-access-checkpoint) covers 69 new theorems and five diagnostics.

689. [ActiveRows](ATL/Complexity/ActiveRows.lean). Removed dense menus and labels from the row controller.
690. [ActiveSchedule](ATL/Complexity/ActiveSchedule.lean). Specified the indexed scheduler using only successor rows, directory, labels and code.
691. [ActiveReplay](ATL/Complexity/ActiveReplay.lean). Proved transition equality with the column-free schedule on all states.
692. [ActiveMachine](ATL/Complexity/ActiveMachine.lean). Combined indexed evaluation and full output projection.
693. [ATLBound](ATL/Complexity/ATLBound.lean). Required a legal first halt, the semantic region, the exterior frame and executable agreement.
694. [ActiveBound](ATL/Complexity/ActiveBound.lean). Bounded the complete indexed query by 477mℓ live steps.
695. [ActiveAnswer](ATL/Complexity/ActiveAnswer.lean). Made the fuel computable from headers and proved game preparation reusable.
696. [DenseBound](ATL/Complexity/DenseBound.lean). Isolated conversion, mask, menu and evaluation terms on dense tables.
697. [DenseLinear](ATL/Complexity/DenseLinear.lean). Quantified signature bounds before the dense-time constant.
698. [DenseAlphabet](ATL/Complexity/DenseAlphabet.lean). Exhibited the obstruction to an alphabet-independent dense conversion bound.
699. [ActiveSize](ATL/Complexity/ActiveSize.lean). Bounded game-side payload and row metadata by 6m+qp words.
700. [ActiveInput](ATL/Complexity/ActiveInput.lean). Specified live input cells and exhibited a presentation for every game and formula.
701. [IndexedCost](ATL/Complexity/IndexedCost.lean). Classified the word instructions and control transfers of both machines.
702. [IndexedMeter](ATL/Complexity/IndexedMeter.lean). Bounded the charged trace for arbitrary fixed operation prices.
703. [IndexedTime](ATL/Complexity/IndexedTime.lean). Connected the weighted first halt to satisfaction.
704. [ModelChecking](ATL/Complexity/ModelChecking.lean). Proved the indexed bound with one constant for every valid input.
705. [ModelCheckingDense](ATL/Complexity/ModelCheckingDense.lean). Proved the bounded-signature dense result and the uniform setup-sensitive variant.
706. [FinitePorts](ATL/Complexity/FinitePorts.lean). Proved the frame law and simulated stores on finite ports.
707. [FiniteInstruction](ATL/Complexity/FiniteInstruction.lean). Simulated legal word-program traces with identical duration on nine finite banks.
708. [IndexedWidth](ATL/Complexity/IndexedWidth.lean). Bounded checked word widths by twice the index width of the summed dimensions.
709. [FormulaLength](ATL/Complexity/FormulaLength.lean). Transferred the upper bound to every length dominating the occurrence count.
710. [AHK52](ATL/Complexity/AHK52.lean). Paired the indexed linear-time witness with the binary P-completeness theorem.

Blocks 689–710 · [1960a261](https://github.com/david-arruga/atl-lean-formalization/commit/1960a261d9f7db1ff983d364d21ba2ef8f7900cd). [AHK02 Theorem 5.2](docs/ahk52.md). One fixed evaluator returns all truth values and admits a bound C m ℓ for every choice of fixed positive indexed operation prices. The indexed version accepts arbitrary signatures with a live directory, successor rows, flat labels and an addressable formula. The dense version includes game preparation and compilation, with a product bound at bounded signatures and explicit setup terms otherwise. The result uses word and handle access. Physical allocation and native evaluation remain distinct implementation questions.

Lean 4.33.1 completed 842 clean jobs, 840 module replays, 3,503 distinct axiom queries and the independent walk over 32,805 declarations. The [verification record](PROGRESS.md#indexed-time-checkpoint) covers 60 new theorems and four new diagnostics.

Block 711 · [caf58759](https://github.com/david-arruga/atl-lean-formalization/commit/caf587595478015eb0a5a001afc6620c95da618f). [SATInput](ATL/Complexity/SATInput.lean) bounds the unary headers, constructor tags and distinct voting masks together. [SATMatching.encoded](ATL/Complexity/SATMatching.lean) bounds the counted schedule by 2^(7B) candidate/profile tests on B-bit words. SAT-009 remains partial. No machine time is assigned to parsing, table construction or the inside of a test.

Lean 4.33.1 completed an incremental build of 844 jobs with 13 existing warnings. Replay covered 842 modules and the separate SAT check. The audit covered 3,514 distinct queries. The independent dependency walk visited 32,889 declarations from 27,351 roots and found only propext, Classical.choice and Quot.sound.

Block 712 · [b94adc15](https://github.com/david-arruga/atl-lean-formalization/commit/b94adc15ca69cb25c39bc9115a2b5ab75628641d). [SATValidation.validates](ATL/Complexity/SATValidation.lean) checks a supplied signature and one complete tree in at most 43(B+5)⁵ tape steps for any B-bit input. Its transfer theorem reduces SAT-009 to a bounded continuation on valid words. Type construction and elimination still require machine costs.

Lean 4.33.1 completed 847 incremental build jobs with 13 pre-existing warnings. Replay covered 845 modules plus the separate validation check. The audit covered 3,528 distinct queries. The independent dependency walk visited 32,942 declarations from 27,404 roots and found only propext, Classical.choice and Quot.sound.

Block 713 · [9e7eb909](https://github.com/david-arruga/atl-lean-formalization/commit/9e7eb9094a1b73d0ae6b47bbedc2719a8e35adf3). [SATPrepare.complete](ATL/Complexity/SATPrepare.lean) validates and indexes supplied SAT inputs in at most 89(B+5)⁵ tape steps. [SATMarks](ATL/Complexity/SATMarks.lean) proves exact constructor marks, bit preservation and a linear reverse traversal. Closure construction and elimination still require machine costs.

Lean 4.33.1 completed 850 incremental build jobs with 13 pre-existing warnings. Replay covered 848 modules plus the separate indexing check. The audit covered 3,542 distinct queries. The independent dependency walk visited 32,993 declarations from 27,455 roots and found only propext, Classical.choice and Quot.sound.

Block 714 · [2aa580a1](https://github.com/david-arruga/atl-lean-formalization/commit/2aa580a1f55d18c54b5ff0096f070ecbadb75c72). [SATIntervals](ATL/Complexity/SATIntervals.lean) identifies each marked subtree and compares syntax at a common signature. [SATReadback.prepared](ATL/Complexity/SATReadback.lean) reconstructs the ordered closure from the first successful halt by a separate function. The machine time for that function remains open.

Lean 4.33.1 completed 853 incremental build jobs with 13 pre-existing warnings. Replay covered 851 modules plus the separate closure check. The audit covered 3,559 distinct queries. The independent dependency walk visited 33,111 declarations from 27,569 roots and found only propext, Classical.choice and Quot.sound.

Block 715 · [ddc4b4df](https://github.com/david-arruga/atl-lean-formalization/commit/ddc4b4dfc55677f1391fd2596a35540831c63c36). [SATEnd.prepared](ATL/Complexity/SATEnd.lean) locates the exclusive end of any marked subtree in at most 42(B+5)⁵ steps from its start. The scan restores both tracks. The caller must pay for selecting the start and moving between calls.

Lean 4.33.1 completed 857 incremental build jobs with 13 pre-existing warnings. Replay covered 855 modules plus the separate endpoint check. The audit covered 3,568 distinct queries. The independent dependency walk visited 33,156 declarations from 27,613 roots and found only propext, Classical.choice and Quot.sound.

Blocks 716–731 · [15af47f8](https://github.com/david-arruga/atl-lean-formalization/commit/15af47f8e8660e6c8f002e65e27894443c98ae5c). [SATClassify.complete](ATL/Complexity/SATClassify.lean) classifies first occurrences of original subformulas from raw input within 91(B+5)⁷ steps. The head exits at −3 on success. [SATRepresentatives.recover_eq](ATL/Complexity/SATRepresentatives.lean) justifies expanding only first occurrences. This readback remains outside the machine clock.

Lean 4.33.1 completed 873 incremental build jobs with 13 pre-existing warnings. Replay covered 871 modules plus the separate comparison and classification check. The audit covered 3,627 distinct queries, including all 59 new public theorems. The independent dependency walk visited 33,629 declarations from 28,030 roots and found only propext, Classical.choice and Quot.sound.

Blocks 732–741 · [77e83020](https://github.com/david-arruga/atl-lean-formalization/commit/77e83020ad34b5c245c86f09bcc44e159a1e690d). [SATRetain.ordered](ATL/Complexity/SATRetain.lean) recovers the ordered closure by keeping the earliest descriptor for each emitted word. [SATEntryTest.call](ATL/Complexity/SATEntryTest.lean) compares two entries on the classified tape in at most 84(B+5)⁵ + 8B² + 107B + 227 transitions, given both address pins and variant choices. It restores the tape. Selecting the pairs and recording the retained entries still need machine proofs.

Lean 4.33.1 completed 883 incremental build jobs with 13 pre-existing warnings. Replay covered 881 modules and the separate entry comparison check. The audit covered 3,676 distinct queries, including all 49 new public theorems. The independent dependency walk visited 34,017 declarations from 28,408 roots and found only propext, Classical.choice and Quot.sound.

Blocks 742–753 · [35e3dc5b](https://github.com/david-arruga/atl-lean-formalization/commit/35e3dc5bf6e8984d2d80f73acc4ef17120fbe501). [SATCompileRows.complete](ATL/Complexity/SATCompileRows.lean) rejects malformed words or writes the ordered closure descriptor table within 2,112(B+5)⁷ transitions from binary input. The machine returns to −3. [SATRowInterface.expands](ATL/Complexity/SATRowInterface.lean) recovers the closure from the tape and B. The clock covers writing the table. Consumers must pay for reading or expanding it.

Lean 4.33.1 completed 895 incremental build jobs with 13 pre-existing warnings. Replay covered 893 modules and the separate closure table check. The audit covered 3,728 distinct queries, including all 52 new public theorems. The independent dependency walk visited 34,456 declarations from 28,741 roots and found only propext, Classical.choice and Quot.sound.

Blocks 754–769 · [6ad5e97c](https://github.com/david-arruga/atl-lean-formalization/commit/6ad5e97c5df68789aa519b1cae72e94ef1df6b03). [SATEnumerate.complete](ATL/Complexity/SATEnumerate.lean) covers validation, table construction and the full mask cycle with an idle consumer within $2112(B+5)^7 + 2^{4B}(2B+9)$ transitions. [SATMaskTypes](ATL/Complexity/SATMaskTypes.lean) identifies the intermediate masks with all subsets in order and proves that the encoded local filter yields exactly the type list. Its comparison count excludes tape access and output storage.

Lean 4.33.1 completed 911 incremental build jobs with 13 pre-existing warnings. Replay covered 909 modules and the separate mask check. The audit covered 3,795 distinct queries, including all 67 new public theorems. The independent dependency walk visited 34,878 declarations from 29,138 roots and found only propext, Classical.choice and Quot.sound.

Blocks 770–789 · [b3370bac](https://github.com/david-arruga/atl-lean-formalization/commit/b3370bacb7f98494874e53dc852a9de819f08d0f). [SATBuildTypes.complete](ATL/Complexity/SATBuildTypes.lean) constructs the indexed local type vector within $2^{11B+36}$ single-tape transitions from binary input. Its halt bit reports well-formedness. [SATTypeRead.exact_types](ATL/Complexity/SATTypeRead.lean) identifies the decoded rows with the ordered reference types. The clock stops before elimination.

Lean 4.33.1 completed 931 incremental build jobs with 13 pre-existing warnings. Replay covered 929 modules and the separate local type check. The audit covered 3,868 distinct queries, including all 73 new public theorems. The independent dependency walk visited 35,307 declarations from 29,559 roots and found only propext, Classical.choice and Quot.sound.

Blocks 790–807 · [639c79c9](https://github.com/david-arruga/atl-lean-formalization/commit/639c79c9362220050c17e52803563ae17ec7034f). [SATIteration.decision](ATL/Complexity/SATIteration.lean) proves fixed-slot elimination agrees with supplied SAT for positive signatures. [SATPruneMachine.acceptance](ATL/Complexity/SATPruneMachine.lean) implements the final root test on a supplied vector. [SATPruneBound.sufficient](ATL/Complexity/SATPruneBound.lean) proves the EXPTIME upper bound conditional on a restoring row test with a single-exponential clock. The strategic successor and eventuality tests remain machine obligations.

Lean 4.33.1 completed 948 incremental build jobs with 13 pre-existing warnings. Replay covered 946 modules and the separate bank check. The audit covered 3,939 distinct queries, including all 71 new public theorems. The independent dependency walk visited 35,699 declarations from 29,926 roots and found only propext, Classical.choice and Quot.sound.

Blocks 808–818 · [56353057](https://github.com/david-arruga/atl-lean-formalization/commit/5635305728ed4500562c2144b18e802c1bd7b3f0). [SATVoteTape.correct](ATL/Complexity/SATVoteTape.lean) equates the encoded successor search at any live parent with survivesNext for a vector of the prescribed length. [SATVoteBound.budget](ATL/Complexity/SATVoteBound.lean) bounds abstract events per parent on positive signatures. The [machine theorem](ATL/Complexity/SATPruneBound.lean) still requires restoring successor and witness tests with bounded transition counts.

Lean 4.33.1 completed 959 incremental build jobs with 13 pre-existing warnings. Kernel replay covered 957 modules plus the separate vote regression. All 3,983 distinct audit queries ran, including the 44 new public theorems. The independent dependency walk visited 35,878 declarations from 30,083 roots and reported only propext, Classical.choice and Quot.sound.

Blocks 819–827 · [bb9f2d01](https://github.com/david-arruga/atl-lean-formalization/commit/bb9f2d01636880b15f1eefa2ceb7d684b4852479). [SATChildAny.call](ATL/Complexity/SATChildAny.lean) scans the old live vector and restores the parent, scratch track and head. [SATChildSearch.profile](ATL/Complexity/SATChildSearch.lean) recovers the one-profile decision given a restoring matching visitor. [SATChildClock.all_scans](ATL/Complexity/SATChildClock.lean) bounds the scan transitions. Profile control, matching, extended alphabet integration and eventuality witnesses remain open.

Lean 4.33.1 completed 968 incremental build jobs with 13 pre-existing warnings. Kernel replay covered 966 modules and the separate child regression. All 4,012 distinct audit queries ran, including the 29 new public theorems. The independent dependency walk visited 36,018 declarations from 30,220 roots and reported only propext, Classical.choice and Quot.sound.

Blocks 828–834 · [4a52e184](https://github.com/david-arruga/atl-lean-formalization/commit/4a52e184380fd0a697f3a1981e0b1db584b0da7d). [SATPairDecision.compose](ATL/Complexity/SATPairDecision.lean) connects binary input, paired pruning and final acceptance with the original conditional clock. [SATPairFragment.decision](ATL/Complexity/SATPairFragment.lean) gives a concrete machine on words that fail parsing or have no next slots. [SATPairChecks.sufficient](ATL/Complexity/SATPairChecks.lean) still requires bounded one-step and witness tests for unrestricted supplied SAT.

Lean 4.33.1 completed 975 incremental build jobs with 13 pre-existing warnings. Kernel replay covered 973 modules and the separate paired regression. All 4,038 distinct audit queries ran, including 26 new public theorems. The independent dependency walk visited 36,107 declarations from 30,309 roots and reported only propext, Classical.choice and Quot.sound.

Blocks 835–846 · [3420e1bc](https://github.com/david-arruga/atl-lean-formalization/commit/3420e1bca18083461bc812e41f6d6c48823a67db). [SATSlotMatch.call](ATL/Complexity/SATSlotMatch.lean) implements Matches on typed rows given restoring vote guards. [SATSingleNext.call](ATL/Complexity/SATSingleNext.lean) supplies a concrete next test for one slot. [SATSingleDecision.exponential](ATL/Complexity/SATSingleDecision.lean) covers parse failures and one-slot inputs without eventuality claims. General profile generation, vote guards and witness tests remain open.

Lean 4.33.1 completed 987 incremental build jobs with 13 pre-existing warnings. Kernel replay covered 985 modules and the separate matching regression. All 4,076 distinct audit queries ran, including 38 new public theorems. The independent dependency walk visited 36,288 declarations from 30,482 roots and reported only propext, Classical.choice and Quot.sound.

Blocks 847–859 · [70a9ba3e](https://github.com/david-arruga/atl-lean-formalization/commit/70a9ba3e0d5e62c8901662592e3f194797d10303). [SATRankIndex.index](ATL/Complexity/SATRankIndex.lean) identifies the slot number from earlier retained words. [SATRankGuard.index](ATL/Complexity/SATRankGuard.lean) checks a fixed index and restores both rows. [SATCommonDecision.exponential](ATL/Complexity/SATCommonDecision.lean) gives one machine per fixed positive slot count for a shared nonempty proper coalition without eventuality claims. Uniform guards, profile control and witnesses remain open.

Lean 4.33.1 completed 1,000 incremental build jobs with 13 pre-existing warnings. Kernel replay covered 998 modules and the separate rank regression. All 4,123 distinct audit queries ran, including 47 new public theorems. The independent dependency walk visited 36,531 declarations from 30,715 roots and reported only propext, Classical.choice and Quot.sound.

Blocks 860–877 · [39f30601](https://github.com/david-arruga/atl-lean-formalization/commit/39f3060107bbb6574631e69ae8c28a2137eb2ee1). [SATRegisterEqual.index](ATL/Complexity/SATRegisterEqual.lean) checks a slot number supplied on tape. [SATRegisterTeams.call](ATL/Complexity/SATRegisterTeams.lean) verifies that every retained next request has a nonempty proper coalition. Neither loop needs the slot count in finite control. Two distinct coalitions can pass this test. The common-coalition decision still assumes a fixed positive slot count and excludes eventuality claims.

Lean 4.33.1 completed 1,018 build jobs with 13 pre-existing warnings. Kernel replay covered 1,016 modules and the separate register regression. All 4,183 distinct audit queries ran, including 60 new public theorems. The independent dependency walk visited 36,922 declarations from 31,105 roots and reported only propext, Classical.choice and Quot.sound.

Blocks 878–886 · [ecfc98cc](https://github.com/david-arruga/atl-lean-formalization/commit/ecfc98ccd394a0e12ffaab09349ea6397f00b536). [SATCommonCheck.spec](ATL/Complexity/SATCommonCheck.lean) characterizes a positive number of retained slots sharing one nonempty proper coalition. [SATBoundedDecision.exponential](ATL/Complexity/SATBoundedDecision.lean) covers all such inputs up to a fixed slot ceiling without eventuality claims. The structural test works for arbitrary counts. The decision machine still depends on the ceiling.

Lean 4.33.1 completed 1,027 build jobs with 13 pre-existing warnings. Kernel replay covered 1,025 modules and the separate register regression. All 4,208 distinct audit queries ran, including 25 new public theorems. The independent dependency walk visited 37,098 declarations from 31,281 roots and reported only propext, Classical.choice and Quot.sound.

Blocks 887–906 · [8072d1c3](https://github.com/david-arruga/atl-lean-formalization/commit/8072d1c326f672cd3b513ad1c4f5c58558dcb40d). [SATUniformCommon.exponential](ATL/Complexity/SATUniformCommon.lean) removes the slot ceiling. The same binary machine works for every positive number of retained next requests sharing one nonempty proper coalition, provided the closure has no eventuality claims. It also rejects malformed words. General coalitions and eventuality witnesses remain open.

Lean 4.33.1 completed 1,047 build jobs with 13 pre-existing warnings. Kernel replay covered 1,045 modules and the separate matrix regression. All 4,267 distinct audit queries ran, including 59 new public theorems. The independent dependency walk visited 37,413 declarations from 31,596 roots and reported only propext, Classical.choice and Quot.sound.

Blocks 907–926 · [c3bcc563](https://github.com/david-arruga/atl-lean-formalization/commit/c3bcc563ac44bf9093289c54005979b225067440). [SATProfileDirect.all_signed](ATL/Complexity/SATProfileDirect.lean) equates universal legal successor search with universal signed matching for arbitrary coalitions and a positive slot count. [SATProfileSearch.call](ATL/Complexity/SATProfileSearch.lean) includes zero slots and implements profile enumeration given two unary sizes and a restoring child test. Producing those sizes from the input, implementing physical guards, integrating the visitor and checking eventualities remain open.

Lean 4.33.1 completed 1,067 build jobs with 13 pre-existing warnings. Kernel replay covered 1,065 modules and the separate profile regression. All 4,332 distinct audit queries ran, including 65 new public theorems. The independent dependency walk visited 37,797 declarations from 31,952 roots and reported only propext, Classical.choice and Quot.sound.

Blocks 927–950 · [eb1a243c](https://github.com/david-arruga/atl-lean-formalization/commit/eb1a243c22c455f56521a316b670eb45284a01ef). [SATSizeNext.nextTest](ATL/Complexity/SATSizeNext.lean) derives both unary sizes and restores a clean live row given a profile visitor. [SATGuardContract.semantic](ATL/Complexity/SATGuardContract.lean) verifies both signed guards for any active request on prepared tracks. The guard board still needs to be constructed inside the live-child scan. Eventuality witnesses and SAT-011 hardness remain separate.

Lean 4.33.1 completed 1,091 build jobs with 13 pre-existing warnings. Kernel replay covered 1,089 modules and the separate guard regression. All 4,420 distinct audit queries ran, including 88 new public theorems. The independent dependency walk visited 38,291 declarations from 32,442 roots and reported only propext, Classical.choice and Quot.sound.

Blocks 951–968 · [86d17496](https://github.com/david-arruga/atl-lean-formalization/commit/86d17496f9f3c747f0ff2ba31302e1de3b9ab743). [SATAdapterNext.call](ATL/Complexity/SATAdapterNext.lean) checks every required successor on a live row, including zero retained requests and arbitrary coalitions. [SATAdapterDecision.exponential](ATL/Complexity/SATAdapterDecision.lean) decides supplied inputs whose closure contains no eventuality claim within 2^(350(B+2)²) transitions for B input bits. Eventuality witnesses and SAT-011 hardness remain open.

Lean 4.33.1 completed 1,109 build jobs with 13 pre-existing warnings. Kernel replay covered 1,107 modules and the separate adapter regression. All 4,473 distinct audit queries ran, including 53 new public theorems. The independent dependency walk visited 38,659 declarations from 32,810 roots and reported only propext, Classical.choice and Quot.sound.

Blocks 969–978 · [9ad7cb96](https://github.com/david-arruga/atl-lean-formalization/commit/9ad7cb964cf7ded9756111a783d78aa4ff637f12). [SATWitnessLayers.correct](ATL/Complexity/SATWitnessLayers.lean) connects two Boolean buffers to finite witnesses for until and negated always. [SATWitnessScan.call](ATL/Complexity/SATWitnessScan.lean) checks a child on a prepared previous-layer bank. A complete restoring controller for witness layers and SAT-011 hardness remain open. The binary time theorem still assumes no eventuality claims.

Lean 4.33.1 completed 1,119 build jobs with 13 pre-existing warnings. Kernel replay covered 1,117 modules and the separate witness regression. All 4,503 distinct audit queries ran, including 30 new public theorems. The independent dependency walk visited 38,822 declarations from 32,972 roots and reported only propext, Classical.choice and Quot.sound.

Blocks 979–995 · [6cf79c6a](https://github.com/david-arruga/atl-lean-formalization/commit/6cf79c6a979af9dac93c4c429a5b1474b5ee83f4). [SATDirectionLayer.call](ATL/Complexity/SATDirectionLayer.lean) computes one witness cell for either until or negated always within 2^(20B+55) transitions. It starts at the temporal occurrence with the previous layer already scattered, restores the tape and exits at −3. The layer sweep and its integration into elimination remain open. The binary decision bound still assumes no eventuality claims. SAT-011 hardness remains independent.

Lean 4.33.1 completed 1,136 build jobs with 13 pre-existing warnings. Kernel replay covered 1,134 modules and the separate witness-cell regression. All 4,542 distinct audit queries ran, including 39 new public theorems. The independent dependency walk visited 39,090 declarations from 33,240 roots and reported only propext, Classical.choice and Quot.sound.

Blocks 996–1023 · [cfb238f0](https://github.com/david-arruga/atl-lean-formalization/commit/cfb238f0054c06b86aa52d0c65881a818fb89d98). **SAT-009 proved.** [SATFullDecision.membership](ATL/Complexity/SATFullDecision.lean) places finite CGS satisfiability with a supplied positive player signature in EXPTIME. One deterministic machine handles every binary word, including malformed inputs, with a first halt by 2^(364(B+2)²) transitions for B input bits. There is no restriction on eventuality claims. SAT-011 hardness and the other signature transfers remain separate.

Lean 4.33.1 completed 1,164 build jobs with 13 pre-existing warnings. Kernel replay covered 1,162 modules and the separate binary SAT regression. All 4,620 distinct audit queries ran, including 78 new public theorems. The independent dependency walk visited 39,662 declarations from 33,809 roots and reported only propext, Classical.choice and Quot.sound.

Blocks 1024–1038 · [f9fbcd60](https://github.com/david-arruga/atl-lean-formalization/commit/f9fbcd6001af9cbe38166622095659b25e21130d). **SAT-011 partial.** [HardReduction.semantic](ATL/Complexity/HardReduction.lean) gives each EXPTIME language a fixed machine and exponent. For every input, the resulting formula has a finite serial model exactly when the machine accepts. [HardFragment.fragment](ATL/Complexity/HardFragment.lean) restricts the syntax to Booleans, AX and AG. The polynomial-time binary writer and the charged transfer to ATL remain open.

Lean 4.33.1 completed 1,179 build jobs with 13 pre-existing warnings. Kernel replay covered 1,177 modules and the separate [regression](checks/HardCTL.lean). The dependency traversal visited 40,117 declarations from 34,168 roots and found only propext, Classical.choice and Quot.sound. All 4,677 audit queries ran, including 57 new theorems. Interpreted and native checks agreed on all three offsets at 2,044 addresses across nine clock widths and six formula trees. The regression proves the immediate-halt equivalence for either answer and arbitrary input.

Blocks 1039–1045 · [e3651240](https://github.com/david-arruga/atl-lean-formalization/commit/e3651240b1fd2c02b573e174a43ffbdab5588569). **SAT-011 and SAT-014 remain partial.** [HardPolynomial.translation](ATL/Complexity/HardPolynomial.lean) maps every EXPTIME language to supplied-signature ATL satisfiability on binary words. It preserves membership and bounds output length by a polynomial. The target uses one player. [HardWriter.complete_of_writer](ATL/Complexity/HardWriter.lean) still requires a transducer that emits those bits and first halts in polynomial time.

Lean 4.33.1 completed 1,186 build jobs with 13 pre-existing warnings. Kernel replay covered 1,184 modules and the [binary regression](checks/HardWord.lean). The dependency traversal visited 40,239 declarations from 34,290 roots and found only propext, Classical.choice and Quot.sound. All 4,710 audit queries ran, including 33 new theorems. Interpreted and native executions agreed on 18 examples. Each round trip preserved the word, and the parser rejected both a missing last bit and an extra trailing bit.

Blocks 1046–1057 · [f81db1ae](https://github.com/david-arruga/atl-lean-formalization/commit/f81db1ae6e044f5731ec2e4bbe8d198e37c03c62). **SAT-011 and SAT-014 remain partial.** [HardStream.exactStream](ATL/Complexity/HardStream.lean) emits the entire polynomial-length one-player ATL translation in canonical order without building the formula tree. [HardHeaderMachine](ATL/Complexity/HardHeaderMachine.lean) proves logarithmic work space and polynomial time for both headers. The payload still needs a transducer with a proved first-halt bound.

Lean 4.33.1 completed 1,198 build jobs with 13 pre-existing warnings. Kernel replay covered 1,196 modules and the [stream regression](checks/HardStream.lean). The dependency traversal visited 40,389 declarations from 34,440 roots and found only propext, Classical.choice and Quot.sound. All 4,765 audit queries ran, including 55 new theorems. Interpreted and native executions agreed on 19 complete stream comparisons and six header simulations.

Blocks 1058–1077 · [7bb2b424](https://github.com/david-arruga/atl-lean-formalization/commit/7bb2b4244e8792c2f2616d03bd771459b151e3d8). **SAT-011 and SAT-014 remain partial.** [HardGuardMachine.timed](ATL/Complexity/HardGuardMachine.lean) gives a polynomial-time tape transducer for the exact prefix through the time-zero guard. [HardGuard.split](ATL/Complexity/HardGuard.lean) identifies the remaining word. It starts with the initial row. The complete writer still needs its own first-halt proof.

Lean 4.33.1 completed 1,218 build jobs with 13 pre-existing warnings. Kernel replay covered 1,216 modules and the [regression](checks/HardGuard.lean). The dependency traversal visited 40,987 declarations from 35,031 roots and found only propext, Classical.choice and Quot.sound. All 4,848 audit queries ran, including 83 new theorems. Interpreted and native executions agreed on 18 word comparisons and two tape simulations. The optional `--extended` simulation through the guard was still pending at the checkpoint and is excluded from these counts.

Blocks 1078–1098 · [3efb9846](https://github.com/david-arruga/atl-lean-formalization/commit/3efb98463a849dc68e1eb0ebe90e5ac93aaded95). **Supplied-signature ATL satisfiability is EXPTIME-complete on finite CGSs.** [SuppliedComplete.complete](ATL/Complexity/SuppliedComplete.lean) combines the deterministic upper bound with a logarithmic-space reduction from every EXPTIME language. The reduction uses one player. [SerialHardness.hard](ATL/Complexity/SerialHardness.lean) proves finite serial CTL hardness with Booleans, AX and AG. Both classifications use polynomial-time many-one reductions. SAT-011 and the CGS formulation of SAT-014 are proved.

Lean 4.33.1 completed 1,239 build jobs with 13 pre-existing warnings. Kernel replay covered 1,237 modules and the separate [regression](checks/SuppliedComplete.lean). The dependency traversal visited 41,702 declarations from 35,745 roots and found only propext, Classical.choice and Quot.sound. All 4,930 audit queries ran, including 82 new public theorems. The dependency traversal also checked both private shift lemmas. Interpreted and native executions agreed on 511 shift cases and 19 word comparisons. The full tape writer is verified by proof. The regression executes its shift control and checks the canonical word and stream, without simulating the entire reduction.

Blocks 1099–1114 · [3fed18c9](https://github.com/david-arruga/atl-lean-formalization/commit/3fed18c9227a9b57c593e34e842de0d0068fb980). **ATL satisfiability on finite CGSs is EXPTIME-complete for every fixed positive player count.** [FixedComplete.complete](ATL/Complexity/FixedComplete.lean) proves SAT-013 on binary words. The machine checks the player header and charges the rewind. The logarithmic-space reduction emits a full empty mask for every strategic operator. Atom counts may vary.

Lean 4.33.1 completed 1,255 build jobs with 13 pre-existing warnings. Kernel replay covered 1,253 modules and the separate [regression](checks/FixedComplete.lean). The dependency traversal visited 42,048 declarations from 36,091 roots and found only propext, Classical.choice and Quot.sound. All 4,993 audit queries ran, including 63 new theorems. Interpreted and native executions agreed on 3,577 header cases, 20 reduction words and small formula checks. The regression executes the header machine and checks the output decomposition and parser. The full tape reduction and decision bounds are verified by proof.

Blocks 1115–1129 · [40b58e35](https://github.com/david-arruga/atl-lean-formalization/commit/40b58e351f969fffd530c939eefe78af92a5d22c). **Finite ATL validity is EXPTIME-complete for each fixed positive player count.** [ValidComplete.complete](ATL/Complexity/ValidComplete.lean) proves SAT-024 for finite CGSs on binary words. [TightHard.both](ATL/Complexity/TightHard.lean) proves EXPTIME-hardness for both tight and general satisfiability. SAT-017 and SAT-018 still require upper bounds.

Lean 4.33.1 completed 1,270 build jobs with 13 pre-existing warnings. Kernel replay covered 1,268 modules and the separate [regression](checks/ValidComplete.lean). The dependency traversal visited 42,168 declarations from 36,211 roots and found only propext, Classical.choice and Quot.sound. The 5,040 audit queries ran in two groups of 5,024 and 16, including 47 new theorems. Interpreted and native executions agreed on all 2,047 input words of length at most ten for the tag machine, 12 validity output comparisons, four tight output comparisons and small language checks. Proofs establish the full machine bounds. The executable checks exercise the insertion machine, decision predicates and output decompositions.

Blocks 1130–1145 · [10dbbcc0](https://github.com/david-arruga/atl-lean-formalization/commit/10dbbcc01ad29ecec9ae8472e20da40ca7d01295). **General ATL satisfiability on finite CGSs is EXPTIME-complete.** [GeneralComplete.complete](ATL/Complexity/GeneralComplete.lean) proves SAT-018 for binary inputs that permit additional players. A single tape machine handles every source width, including zero. SAT-017 still needs the upper bound for exactly the players named by the formula.

Lean 4.33.1 completed 1,286 build jobs with 13 pre-existing warnings. Kernel replay covered 1,284 modules and the separate [regression](checks/GeneralComplete.lean). The dependency traversal visited 42,321 declarations from 36,360 roots and found only propext, Classical.choice and Quot.sound. All 5,082 audit queries ran, including 42 new theorems. Interpreted and native executions agreed on the conversion machine for 2,047 binary words of length at most ten and 92 structured cases. They also checked the zero-width language distinction. The exponential decision machine is verified by proof.

Blocks 1146–1165 · [b086c7b4](https://github.com/david-arruga/atl-lean-formalization/commit/b086c7b4aca6b111fc4f0aa7bafccb4b0e908e69). **Tight ATL satisfiability on finite CGSs is EXPTIME-complete.** [TightComplete.complete](ATL/Complexity/TightComplete.lean) proves SAT-017 for the binary language requiring exactly the named players. A positive carrier is required, so empty support rejects. The 70 core entries now comprise 65 proved claims and five definitions.

Lean 4.33.1 completed 1,306 build jobs with 13 pre-existing warnings. Kernel replay covered 1,304 modules and the separate [regression](checks/TightComplete.lean). The dependency traversal visited 42,597 declarations from 36,616 roots and found only propext, Classical.choice and Quot.sound. All 5,149 audit queries ran, including 67 new theorems. Interpreted and native executions agreed on 340 mask pairs, 511 short words, twelve structured inputs and the empty versus singleton support checks. These runs exercise compression, preparation and small decision predicates. The full exponential decision bound is verified by proof.

**Blocks 1166–1170** · [3720b9e3](https://github.com/david-arruga/atl-lean-formalization/commit/3720b9e3a62cfcb9988b01fedcaf282430a721da) · [Proof record](PROGRESS.md#coalition-matching-and-its-limits). The [fixed-coalition example](docs/model-representations.md#which-coalitions-must-be-matched) separates the two players. Polarity controls preservation. Image finiteness suffices for the converse via positive theory inclusion or Boolean agreement. The [arrival construction](ATL/Model/Arrival.lean) requires a player and covers states without incoming moves. [Output size](ATL/Model/ArrivalSize.lean) counts listed memberships before serialization.

Lean 4.33.1 completed 1,313 build jobs with 13 pre-existing warnings. Kernel replay matched all 1,311 library and example modules, including the import root. The [matrix](checks/CoalitionMatrices.lean) and [arrival](checks/Arrival.lean) regressions also passed separate kernel replay. The 5,194 distinct axiom queries matched the driver exactly. The dependency traversal visited 42,773 declarations from 36,789 roots and found only propext, Classical.choice and Quot.sound.

**Blocks 1171–1175** · [55d8c550](https://github.com/david-arruga/atl-lean-formalization/commit/55d8c550ea5c19a174d8ae866245834dfb60c5df) · [Proof record](PROGRESS.md#effectivity-and-atl-validity). Exact representation uses unrestricted nonempty action types. A cofinite one-player example rules out representation from playability alone. The abstract soundness proof uses only playability and extremal fixed points. With a positive finite indexed player signature and a base atom, original ATL has the same validities on finite CGSs and playable models.

Lean 4.33.1 completed 1,318 build jobs with 13 unchanged warnings. Kernel replay matched all 1,316 expected modules. The separate [boundary regression](checks/Effectivity.lean) compiled and passed replay. All 5,233 distinct axiom queries ran, including 39 new public results. The dependency traversal visited 42,894 declarations from 36,910 roots and found only propext, Classical.choice and Quot.sound.

**Inventory.** 118 unique IDs across all roles with 5 definitions, 87 proved, 8 partial and 18 open. The core subset contains 70 IDs: 5 definitions, 65 proved, 0 partial and 0 open. The four interface groups (agreement, encoding, machines, cell values) sit outside these counts. Counts do not measure percentage completion.

**Blocks 1176–1179** · [09f39c23](https://github.com/david-arruga/atl-lean-formalization/commit/09f39c2305a0ebd365947fb2f05a2eae1fa012a1) · [Proof record](PROGRESS.md#alternation-free-amc). [The embedding](ATL/Expressiveness/AMCTranslation.lean) quantifies over all valuations. [Strictness](ATL/Expressiveness/AMCStrictness.lean) reuses the release family on 4m+1 states for an ATL candidate of m nodes. No comparison for ATL* is claimed.

Lean 4.33.1 completed 1,322 build jobs with 13 unchanged warnings. Kernel replay matched all 1,320 expected modules. The separate [binding regression](checks/AMC.lean) compiled and passed replay. All 5,256 distinct axiom queries ran, including 23 new public results. The dependency traversal visited 43,128 declarations from 37,144 roots and found only propext, Classical.choice and Quot.sound.

**Inventory after block 1179.** 118 unique IDs with 5 definitions, 89 proved, 6 partial and 18 open.

**Blocks 1180–1185** · [5395e210](https://github.com/david-arruga/atl-lean-formalization/commit/5395e210f50d77e76df67b969118bde6a9786b7d) · [Proof record](PROGRESS.md#recurrence-and-persistence). The [separation](ATL/Expressiveness/FiniteRecurrence.lean) uses one indexed game with 4m+4 states for each objective and proposed definition of m nodes. The [positive cases](ATL/Expressiveness/RecurrencePolarity.lean) hold for arbitrary games. The CTL obstruction is proved in the repository.

Lean 4.33.1 completed 1,328 build jobs with 13 unchanged warnings. Kernel replay matched all 1,326 expected modules. The separate [table regression](checks/Recurrence.lean) compiled and passed replay. All 5,301 distinct axiom queries ran, including 45 new public results. The dependency traversal visited 43,350 declarations from 37,300 roots and found only propext, Classical.choice and Quot.sound.

**Inventory after block 1185.** 118 unique IDs with 5 definitions, 90 proved, 6 partial and 17 open.

**Blocks 1186–1189** · [acab8f1d](https://github.com/david-arruga/atl-lean-formalization/commit/acab8f1d763a2ca83662c3d37852c3ac076b5f74) · [Proof record](PROGRESS.md#independent-choices-and-branching). The [size result](ATL/Satisfiability/BranchingEncoding.lean) counts the two unary headers, syntax tags, masks and atom indices. The [transition minimum](ATL/Satisfiability/BranchingRows.lean) counts one entry per legal joint profile. These are separate measures.

Lean 4.33.1 completed 1,332 build jobs with 13 unchanged warnings. Kernel replay matched all 1,330 expected modules. The separate [branching regression](checks/Branching.lean) compiled and passed replay. All 5,330 distinct axiom queries ran, including 29 new public results. The dependency traversal visited 43,434 declarations from 37,380 roots and found only propext, Classical.choice and Quot.sound.

**Inventory after block 1189.** 118 unique IDs with 5 definitions, 91 proved, 6 partial and 16 open. Ten of the twelve priority targets are proved. EQ-006 and REP-004 are partial.

**Blocks 1190–1194** · [34b14b7d](https://github.com/david-arruga/atl-lean-formalization/commit/34b14b7db05849529e0baced196ad1161516ebd1) · [Proof record](PROGRESS.md#listed-ats-compilation). The source is typed and contains lists of proposals. For arbitrary rows, the inspection bound charges menu positions even when a proposal is empty. Validity lets listed membership counts bound those positions. [The remaining costs](docs/listed-ats.md#what-the-counts-exclude) prevent promotion of REP-004.

Lean 4.33.1 completed 1,337 build jobs with 13 unchanged warnings. Kernel replay matched all 1,335 expected modules. The separate [listed ATS regression](checks/ListedATS.lean) compiled and passed replay. All 5,384 distinct axiom queries ran, including 54 new public results. The dependency traversal visited 43,707 declarations from 37,649 roots and found only propext, Classical.choice and Quot.sound.

**Blocks 1195–1202** · [95d383d7](https://github.com/david-arruga/atl-lean-formalization/commit/95d383d7c5030c79ea4391b1f4bc8de3e0c23c88) · [Proof record](PROGRESS.md#binary-ats-input). The [binary source](docs/listed-ats.md#binary-source) preserves order and repetitions. A valid input of B bits yields at most $B2^{\lfloor B/4\rfloor}$ transitions. The [growth family](docs/listed-ats.md#growth-with-redundant-choices) distinguishes profile preservation from ATL equivalence. The [event model](docs/listed-ats.md#what-the-counts-exclude) leaves primitive operation costs open.

Lean 4.33.1 completed 1,347 build jobs with 13 unchanged warnings. Kernel replay matched all 1,345 expected modules. The separate [listed ATS regression](checks/ListedATS.lean) compiled and passed replay. All 5,465 distinct axiom queries ran, including 81 new public results. The dependency traversal visited 44,202 declarations from 38,135 roots and found only propext, Classical.choice and Quot.sound.

**Blocks 1203–1209** · [77e7e4a1](https://github.com/david-arruga/atl-lean-formalization/commit/77e7e4a1b5a91076ddbd8ccbfcaf548bd3ad0927) · [Proof record](PROGRESS.md#ats-source-traversal). Pull.compile charges every completed directory once. Its total is at most $4B+2$ on malformed words and $2^{4B+6}+B$ on all words. The [mask family](docs/listed-ats.md#why-change-the-mask-reader) exposes quadratic traversal in the old guard. The [remaining costs](docs/listed-ats.md#what-the-counts-exclude) include work on local copies and partial staging lists.

Lean 4.33.1 completed 1,354 build jobs with 13 unchanged warnings. Kernel replay matched all 1,352 expected modules. The separate [listed ATS regression](checks/ListedATS.lean) compiled and passed replay. All 5,519 distinct axiom queries ran, including 54 new public results. The dependency traversal visited 44,538 declarations from 38,466 roots and found only propext, Classical.choice and Quot.sound.

**Blocks 1210–1215** · [e46b9ab1](https://github.com/david-arruga/atl-lean-formalization/commit/e46b9ab11350e840417565f7572e5853f399b484) · [Proof record](PROGRESS.md#ats-local-reading-costs). Six local counts add at most 13 events per extracted bit. The total is at most $17B+2$ on malformed words and $2^{4B+6}+14B$ on all words. [Index staging](ATL/Encoding/ListedIndexStaging.lean) covers arbitrary successful prefixes before a failed index. [Balance](ATL/Encoding/ListedStagingBalance.lean) distinguishes incomplete frames from failed queries. See [the cost boundary](docs/listed-ats.md#what-the-counts-exclude).

Verification completed on 19 December 2026. Lean 4.33.1 completed 1,360 build jobs with 13 unchanged warnings. Kernel replay matched all 1,358 expected modules. The [grid regression](checks/ListedATS.lean) and [short input sweep](checks/ListedShort.lean) compiled and passed replay. The executable sweep found zero mismatches on 1,048,575 words. All 5,559 distinct axiom queries ran, including 40 new public results. The dependency traversal visited 44,796 declarations from 38,722 roots and found only propext, Classical.choice and Quot.sound.

**Blocks 1216–1223** · [357dbb7a](https://github.com/david-arruga/atl-lean-formalization/commit/357dbb7a5489994bd4241ab1c925055e8964c93f) · [Proof record](PROGRESS.md#ats-index-arithmetic). The new reader returns precisely the reference index and suffix. Unused full codes incur the complete arithmetic pass. Truncated fields still incur source reads. [Register acceptance](ATL/Encoding/ListedRegisterReader.lean) with a binary domain fits the [arithmetic reservation](docs/listed-ats.md#counts-and-register-operations). See [remaining costs](docs/listed-ats.md#what-the-counts-exclude).

Lean 4.33.1 completed 1,368 build jobs with 13 unchanged warnings. Kernel replay matched all 1,366 expected modules. The [grid](checks/ListedATS.lean), [short input](checks/ListedShort.lean) and [arithmetic](checks/ListedArithmetic.lean) checks compiled and passed replay. Executable sweeps found zero mismatches on 1,048,575 short words and 88,154 index cases. All 5,624 distinct axiom queries ran, including 65 new public results. The dependency traversal visited 45,103 declarations from 39,027 roots and found only propext, Classical.choice and Quot.sound.

**Blocks 1224–1231** · [ea06970c](https://github.com/david-arruga/atl-lean-formalization/commit/ea06970cba004dc5d9f6a8e875f271d7c73c4e20) · [Proof record](PROGRESS.md#ats-header-preparation). The [header fee](ATL/Encoding/ListedHeaderExact.lean) for a complete signature is independent of every later field. Failed final headers preserve prior work. The [reservation](docs/listed-ats.md#reuse-and-scope) includes separate digit sweeps for the typed natural counter. See [remaining costs](docs/listed-ats.md#what-the-counts-exclude).

Lean 4.33.1 completed 1,376 build jobs with 13 unchanged warnings. Kernel replay matched all 1,374 expected modules. The [grid](checks/ListedATS.lean), [short input](checks/ListedShort.lean) and [header](checks/ListedHeaders.lean) checks compiled and passed replay. The executable checks found zero mismatches on 1,048,575 short words and tested terminated and unterminated headers from 0 through 1,025. All 5,676 distinct axiom queries ran, including 52 new public results. The dependency traversal visited 45,413 declarations from 39,332 roots and found only propext, Classical.choice and Quot.sound.

**Blocks 1232–1240** · [533ffb0e](https://github.com/david-arruga/atl-lean-formalization/commit/533ffb0e2bf4c958b9f3dc659805cb71a24226a6) · [Proof record](PROGRESS.md#ats-directory-access). The nested writer agrees with Field.pack. [Directory.executeFlat](ATL/Encoding/ListedDirectoryFrame.lean) reproduces the cached receipt, with flat construction and requests charged separately. The [request bound](ATL/Encoding/ListedDirectoryEndpoint.lean) applies to a supplied list. A failed last row retains only the earlier menu slots. See [remaining costs](docs/listed-ats.md#what-the-counts-exclude).

Lean 4.33.1 completed 1,385 build jobs with 13 unchanged warnings. Kernel replay matched all 1,383 expected modules. The [grid](checks/ListedATS.lean), [short input](checks/ListedShort.lean) and [directory](checks/ListedDirectory.lean) checks compiled and passed replay. Executable sweeps covered 1,048,575 short words, 28,900 coordinates across 289 shapes and 87,381 pairs of adder operands without discrepancies. All 5,735 distinct axiom queries ran, including 59 new public results. The dependency traversal visited 45,696 declarations from 39,611 roots and found only propext, Classical.choice and Quot.sound.

**Blocks 1241–1250** · [eb99b7a1](https://github.com/david-arruga/atl-lean-formalization/commit/eb99b7a11f943270297bc82bc0d9c94374664909) · [Proof record](PROGRESS.md#ats-lookup-schedules). With q states, k players and T profiles, the direct schedule makes q(k+1)+kT flat requests. The buffered schedule makes qk and shifts the direct sequence to local reads. [The comparison](ATL/Encoding/ListedRequestComparison.lean) gives the precise crossover for the selected reservation. See [remaining costs](docs/listed-ats.md#what-the-counts-exclude).

Lean 4.33.1 completed 1,395 build jobs with 13 unchanged warnings. Kernel replay matched all 1,393 expected modules. The [grid](checks/ListedATS.lean), [short input](checks/ListedShort.lean) and [request](checks/ListedRequests.lean) checks compiled and passed replay. Executable sweeps checked 1,048,575 short words and the ordered traces for family parameters 0 through 10 without discrepancies. All 5,797 distinct axiom queries ran, including 62 new public results. The dependency traversal visited 46,012 declarations from 39,911 roots and found only propext, Classical.choice and Quot.sound.

**Blocks 1251–1258** · [9e78c404](https://github.com/david-arruga/atl-lean-formalization/commit/9e78c404d8bbd6db22b58bacfa575bf6dd529ce7) · [Proof record](PROGRESS.md#ats-profile-traversal). The [cursor](ATL/Encoding/ListedProfileWalk.lean) visits k action cells per profile. The [additional budget](ATL/Encoding/ListedProfileBudget.lean) counts suffix visits, action writes, alternative lists and cursor reads. It is the same in both directory modes. The [one-profile family](ATL/Encoding/ListedProfileWitness.lean) isolates the effect of restarting each lookup. See [remaining costs](docs/listed-ats.md#what-the-counts-exclude).

Lean 4.33.1 completed 1,403 build jobs with 13 unchanged warnings. Kernel replay matched all 1,401 expected modules. The [grid](checks/ListedATS.lean), [short input](checks/ListedShort.lean), [request](checks/ListedRequests.lean) and [profile](checks/ListedProfiles.lean) checks compiled and passed replay. Executable sweeps covered 1,048,575 short words, request family parameters 0 through 10, 216 menu triples and one-profile games with 1 through 128 players without discrepancies. All 5,851 distinct axiom queries ran, including 54 new public results. The dependency traversal visited 46,339 declarations from 40,237 roots and found only propext, Classical.choice and Quot.sound.

**Blocks 1259–1266 · REP-004.** [Menu preparation](PROGRESS.md#ats-menu-cursor) shares each size between profile generation and header emission. The comparison with nested projections counts forwarding steps explicitly. The new reservation replaces two earlier charges and preserves the comparison between schedules.

Lean 4.33.1 completed 1,411 build jobs with 13 unchanged warnings. Kernel replay matched all 1,409 expected modules. The [grid](checks/ListedATS.lean), [short input](checks/ListedShort.lean), [request](checks/ListedRequests.lean), [profile](checks/ListedProfiles.lean) and [radix](checks/ListedRadix.lean) checks compiled and passed replay. Executable sweeps covered 1,048,575 short words, request family parameters 0 through 10, 216 menu triples, one-profile games with 1 through 128 players and binary countdowns from 0 through 257. All 5,902 distinct axiom queries ran, including 51 new public results. The dependency traversal visited 46,591 declarations from 40,485 roots and found only propext, Classical.choice and Quot.sound.

**Blocks 1267–1272 · REP-004.** [State comparison](PROGRESS.md#ats-state-comparison) charges field positions and paired digit tests. The bounds use the total membership payload across rows. The stronger bound requires valid intersections. The machine cost of constructing the fields remains separate.

Lean 4.33.1 completed 1,417 build jobs with 13 existing warnings. Kernel replay matched all 1,415 modules. The [state comparison](checks/ListedStateDigits.lean), [grid](checks/ListedATS.lean), [short input](checks/ListedShort.lean), [request](checks/ListedRequests.lean), [profile](checks/ListedProfiles.lean) and [radix](checks/ListedRadix.lean) regressions compiled and passed replay. Executable sweeps included 93,665 identifier pairs, 14,641 pairs of proposals and 1,048,575 short words. All 5,939 distinct axiom queries ran, including 37 new results. The dependency traversal visited 46,710 declarations from 40,604 roots and found only propext, Classical.choice and Quot.sound.

**Blocks 1273–1279 · REP-004.** [Binary selection](PROGRESS.md#ats-proposal-selection) preserves the selected proposal and the inspection count even on exhausted lists. Mirroring local indices bounds the aggregate over complete profiles. The reservation is exact on the one-state family with one action per player. It measures logical events.

Lean 4.33.1 completed 1,424 build jobs with 13 unchanged warnings. Kernel replay matched all 1,422 modules. The [selection](checks/ListedPick.lean), [state comparison](checks/ListedStateDigits.lean), [grid](checks/ListedATS.lean), [short input](checks/ListedShort.lean), [request](checks/ListedRequests.lean), [profile](checks/ListedProfiles.lean) and [radix](checks/ListedRadix.lean) regressions compiled and passed replay. Executable sweeps included 8,580 length and index pairs, 24 additional boundary trials and 1,048,575 short words. All 5,975 distinct axiom queries ran, including 36 new results. The dependency traversal visited 46,819 declarations from 40,700 roots and found only propext, Classical.choice and Quot.sound.

**Blocks 1280–1286 · REP-004.** [Set normalization](PROGRESS.md#extensional-ats-size) identifies equal moves by membership, preserves validity and gives an alternating bisimulation on equal states. Input and output bounds expose labels and the query separately. The optional normalization pass has no machine-time certificate.

Lean 4.33.1 completed 1,431 build jobs with 13 unchanged warnings. Kernel replay matched all 1,429 modules. The [set](checks/ListedSets.lean), [selection](checks/ListedPick.lean), [state comparison](checks/ListedStateDigits.lean), [grid](checks/ListedATS.lean), [short input](checks/ListedShort.lean), [request](checks/ListedRequests.lean), [profile](checks/ListedProfiles.lean) and [radix](checks/ListedRadix.lean) regressions compiled and passed replay. Executable sweeps included 2,401 ordered quadruples of proposals, 289 repetition cases and 1,048,575 short words. All 6,022 distinct axiom queries ran, including 47 new results. The dependency traversal visited 46,916 declarations from 40,796 roots and found only propext, Classical.choice and Quot.sound.

**Blocks 1287–1299 · REP-004.** The [forward binary writers](docs/arrival-wire.md) preserve the exact listed ATS, initial point and query. At fixed player count expanded output fits a cubic bit budget. When the signature varies the diagonal family defeats every uniform cubic bound on that word. With a row dictionary the output fits 9N³ bits for N input bits. There are at most N² profile tests and a reservation of 2N³ profile cells even allowing regeneration per proposal. These bounds leave physical execution and the choice of source convention open.

Lean 4.33.1 built 1,444 jobs with 13 pre-existing warnings. Kernel replay matched all 1,442 modules. [Arrival](checks/Arrival.lean), [forward words](checks/ArrivalWire.lean), ListedSets, ListedProfiles, ListedATS, ListedShort, ListedPick, ListedRequests, ListedRadix and ListedStateDigits passed compilation and replay. The full Audit.lean run included the first 51 new queries. All 6,095 distinct axiom queries, including the final 22 additions, also ran together from the imports and print commands. A separate traversal of checked types, bodies and constructors reached 47,172 declarations from 41,051 roots. Only propext, Classical.choice and Quot.sound appeared.

**Blocks 1300–1312 · REP-004.** [Validated slices](docs/arrival-wire.md#validated-slices) supply transition references without typed lookups or a reconstructed formula. The cached writer uses at most (k+1)m generated profile cells. The unary refinement writes at most N² action bits and inspects at most N³. Machine time remains open in both directions. Scope unchanged.

Lean 4.33.1 completed 1,457 jobs with the same 13 warnings. Replay matched all 1,455 modules. Audit.lean completed 6,155 distinct axiom queries. An independent kernel dependency traversal visited 47,526 declarations from 41,401 roots and found only propext, Classical.choice and Quot.sound. [ArrivalSlices](checks/ArrivalSlices.lean) compiled and passed replay with all 729 six-entry tables on three states, 8,191 short words, 64 singleton profiles, 17 diagonal cases and 5,491 unary comparison triples.

**Blocks 1313–1323 · REP-004.** [Serialized row cache](docs/arrival-wire.md#serialized-row-cache) preserves the shared word and bounds selected validation, generation, cache traversal and emission events by 25(N+1)³. With at least two actions per player somewhere, even the expanded word fits 24N³ bits. The extra hypothesis is sufficient and allows different states for different players. Machine time remains open in both directions. Scope unchanged.

Lean 4.33.1 completed 1,468 jobs with the same 13 warnings. Replay matched all 1,466 modules. Audit.lean completed 6,196 distinct axiom queries. An independent kernel dependency traversal visited 47,820 declarations from 41,692 roots and found only propext, Classical.choice and Quot.sound. [Tag intervals](checks/ArrivalTags.lean), [distributed menus](checks/ArrivalActive.lean) and [serialized scans](checks/ArrivalTape.lean) compiled and passed replay. The 729 unequal-menu tables each need 62 framed bits and 345 traversal events.

**Blocks 1324–1331 · REP-004.** [Prepared translation](docs/arrival-wire.md#prepared-translation) reuses the generated profiles to cut the input and write the shared ATS. Acceptance recovers the exact pointed structure, global coverage and query answer. The enlarged event sum is at most 30(N+1)³. The diagonal family attains cubic order for this schedule. Execution costs in both directions and the precise comparison with LMO08 remain open. Scope unchanged.

Lean 4.33.1 completed 1,476 jobs with the same 13 warnings. Replay matched all 1,474 modules. The full Audit.lean run through 1329 included 6,214 axiom queries. All 6,223 final queries, including the nine added in 1330–1331, also ran together from the imports and print commands. The [repository dependency walk](checks/KernelDependencies.lean) visited 48,042 declarations from 41,912 roots. A separate walk of types, bodies and constructors without the explicit recursor rules visited 48,040. Both found only propext, Classical.choice and Quot.sound. All 15 targeted regressions compiled and passed replay. [Generation](checks/ArrivalGenerate.lean) checks 81 four-player menus, 64 one-profile games, 32 rotating or diagonal games, 8,001 word splits and eight missing tables with up to 4,096 players. [Framed scans](checks/ArrivalTape.lean) also verify the new counters on all 729 three-state tables.

**Blocks 1332–1338 · REP-004.** The [restoring scan](docs/arrival-wire.md#restoring-scan) returns the cache and all unary query registers at first completion. The previous tag selection is preserved in order, even after a mismatch. Each nonempty cache needs at most seven times the previous traversal charge in local stack transitions. Full execution in both directions remains open. Scope unchanged.

Lean 4.33.1 completed 1,483 jobs with 13 pre-existing warnings. Replay matched all 1,481 ATL modules. Audit.lean ran 6,247 distinct queries. The repository dependency walk reached 48,360 declarations from 42,230 roots with only propext, Classical.choice and Quot.sound. [Head checks](checks/ArrivalHead.lean) passed compilation and replay on 1,920 independent comparisons, three edge cases and 30 power-of-two boundary scans. The seven earlier arrival regressions also compiled and replayed.

**Blocks 1339–1350 · REP-004.** [Menu execution](docs/arrival-wire.md#menu-execution) derives proposal loops from dense unary menus and returns the shared word exactly. Over all rows, first-completion times sum to at most 102N³+N local transitions. The diagonal reaches cubic order. Functional preparation and the other costs outside the menu control remain pending. Scope unchanged.

Lean 4.33.1 completed 1,495 jobs with 13 pre-existing warnings. Replay matched all 1,493 modules. Audit.lean ran 6,289 distinct queries. The repository dependency walk reached 48,729 declarations from 42,599 roots with only propext, Classical.choice and Quot.sound. All 17 focused regressions compiled and replayed. [Menu checks](checks/ArrivalMenu.lean) cover 135 menu and offset pairs, 32 rotating or diagonal cases, malformed variants and a hand-computed output with two hits followed by a miss.

**Blocks 1351–1363 · REP-004.** [Binary stacks and tapes](docs/arrival-wire.md#binary-stacks-and-tapes) realize the menu controller by top-symbol tests and one push, pop or hold per stack. A fixed fifteen-tape implementation takes two ticks per stack transition. First-halting times for the menu calls total at most 204N³+2N. This excludes the caller and does not settle either full translation time. Scope unchanged.

Lean 4.33.1 completed 1,508 jobs with 13 pre-existing warnings. After excluding an obsolete build artifact from a renamed module, isolated kernel replay matched all 1,506 modules. Audit.lean ran 6,329 distinct queries. The repository dependency walk reached 49,301 declarations from 43,171 roots with only propext, Classical.choice and Quot.sound. [Stack](checks/ArrivalStack.lean), [tape](checks/ArrivalPhysical.lean), menu, head, framed scan and generation checks compiled and replayed. The new sweeps include 508 cache and width pairs and 1,020 primitive stack operations.

**Blocks 1364–1373 · REP-004.** [Unary profile generation](docs/arrival-wire.md#unary-profile-generation) runs from dense menu bits on the same local stack model. The sum of first halts over all rows is at most 30N³+15N²+3N. This includes all intermediate layers, erasures and returns. Framing with binary tags and both full time bounds remain open at this checkpoint.

Lean 4.33.1 completed 1,518 jobs with 13 pre-existing warnings. Isolated kernel replay matched all 1,516 modules. Audit.lean ran 6,369 distinct queries. The repository dependency walk reached 49,581 declarations from 43,451 roots with only propext, Classical.choice and Quot.sound. [Layer](checks/ArrivalLayer.lean), physical, stack, menu and head regressions compiled and replayed. Layer checks include 64 independently generated triples, ten order comparisons and the empty suffix.

**Blocks 1374–1383 · REP-004.** [Binary tag construction](docs/arrival-wire.md#binary-tag-construction) carries the next register between rows. Framing costs at most 20N²+2N. The sum of first halts for generation, tagging and menus is at most 132N³+35N²+6N. The writer agrees on every word. Setup between calls and both complete time comparisons remain open.

Lean 4.33.1 completed 1,528 jobs with 13 pre-existing warnings. Isolated kernel replay matched all 1,526 modules. Audit.lean ran 6,399 distinct queries. The repository dependency walk reached 49,732 declarations from 43,602 roots with only propext, Classical.choice and Quot.sound. All 21 regressions in the [reproduction list](docs/arrival-wire.md) at this checkpoint compiled and replayed. [Ticket](checks/ArrivalTicket.lean) checks 172 endpoint cases including repetitions, 16 games with mutations and a truncated private payload.

**Blocks 1384–1398 · REP-004.** [Integrated row execution](docs/arrival-wire.md#integrated-row-execution) accepts one copy of the labels and menus. The twenty-tape control includes cleanup, preserves the register and width and emits the same shared directory. First halts sum to at most 264N³+78N²+34N physical ticks. Input splitting, initialization and final assembly remain outside these calls.

Lean 4.33.1 completed 1,543 jobs with 13 pre-existing warnings. Isolated kernel replay matched all 1,541 modules. Audit.lean ran 6,448 distinct queries. The repository dependency walk reached 50,197 declarations from 44,066 roots with only propext, Classical.choice and Quot.sound. [RowMachine](checks/ArrivalRowMachine.lean), Ticket, Layer, Physical, Stack, Menu and Head compiled and replayed. Fourteen games test the exact budget, one too few and seven spare. Nine rows compare physical phases, heads and tape windows.

**Blocks 1399–1413 · REP-004.** [Continuous directory execution](docs/arrival-wire.md#continuous-directory-execution) consumes the original row segment in one run on thirty simultaneous tapes. The first halt costs at most 264N³+100N²+64N+2 ticks and is cubic on the diagonal family. It leaves the query untouched, two output stacks and the exact exclusive address. The functional writer agrees on every word. REP-004 stays partial. Validation, initial capacity and register preparation, output assembly, source-size conventions and the reverse machine remain open. No scope change.

Lean 4.33.1 completed 1,558 jobs with 13 pre-existing warnings. Isolated kernel replay matched all 1,556 modules. Audit.lean ran 6,497 distinct queries. The repository dependency walk reached 50,632 declarations from 44,501 roots with only propext, Classical.choice and Quot.sound. All 23 checks in the [reproduction list](docs/arrival-wire.md) compiled and replayed. [Feed](checks/ArrivalFeed.lean) covers 256 independent menu products, 16 games and their malformed variants, and six physical runs including the last pending tick.

**Blocks 1414–1424 · REP-004.** [Counting and restoring rows](docs/arrival-wire.md#counting-and-restoring-rows) replaces Slices.parse in the executable forward writer. From signature counts and the original identifier width, fifteen stacks compute q+m and restore the row suffix in at most 11N²+17N+3 local transitions. The width and initial address computations still belong to the caller at this checkpoint.

Lean 4.33.1 completed 1,569 jobs with 13 pre-existing warnings. Kernel replay matched all 1,567 modules. Audit.lean ran 6,531 distinct queries. The independent dependency walk reached 50,833 declarations from 44,700 roots with only propext, Classical.choice and Quot.sound. Census, Feed, RowMachine, Ticket, Generate and Slices compiled and replayed. [Census](checks/ArrivalCensus.lean) covers 63 varying-row games, 20 diagonal or rotating games, truncations, trailing bits and nine tape checks including a private zero-width case.

**Blocks 1425–1435 · REP-004.** [Widths and addresses](docs/arrival-wire.md#widths-and-addresses) computes both widths, capacity and the padded address of the first hit on fifteen tapes from unary signature counts and a validated row suffix. First completion takes at most twice 19N²+31N+19 ticks. The writer still reads the header and assembles the answer externally.

Lean 4.33.1 completed 1,580 jobs with 13 pre-existing warnings. Kernel replay matched all 1,578 modules. Audit.lean ran 6,567 distinct queries. The independent dependency walk reached 51,131 declarations from 44,998 roots with only propext, Classical.choice and Quot.sound. Prime, Census, Feed, RowMachine and Ticket compiled and replayed. [Prime](checks/ArrivalPrime.lean) checks 155 counter cases and 16 games with mutations.

**Blocks 1436–1447 · REP-004.** [Reading and writing the prefix](docs/arrival-wire.md#reading-and-writing-the-prefix) reads all signature fields and the point from the raw validated bits. A second control widens the point and emits every identity reference. Both first halts have quadratic upper bounds. Their concatenation with the directory and final transfers is the next obligation.

Lean 4.33.1 completed 1,592 jobs with 13 pre-existing warnings. Kernel replay matched all 1,590 modules. Audit.lean ran 6,602 distinct queries. The independent dependency walk reached 51,414 declarations from 45,281 roots with only propext, Classical.choice and Quot.sound. Prefix, Prime, Census, Feed, RowMachine and Ticket compiled and replayed. [Prefix](checks/ArrivalPrefix.lean) checks 153 varying-row games and 20 diagonal or rotating games.

**Blocks 1448–1460 · REP-004.** [The complete validated run](docs/arrival-wire.md#the-complete-validated-run) takes the original bits on one of thirty tapes. By the first halt the same tape holds the complete shared word. The physical budget is 282N³+142N²+150N+76 for N input bits. The guard agrees with decoding on arbitrary words but its cost is excluded.

Lean 4.33.1 completed 1,605 jobs with 13 pre-existing warnings. Kernel replay covered every one of the 1,603 tracked modules and also saw the subsequent local ArrivalMeasureUnits. Audit.lean ran 6,641 distinct queries. The independent dependency walk reached 51,779 declarations from 45,646 roots with only propext, Classical.choice and Quot.sound. Engine, Prefix, Prime, Census, Feed, RowMachine and Ticket compiled and replayed. [Engine](checks/ArrivalEngine.lean) checks 68 games with mutations and four physical traces including every output cell.

**Blocks 1461–1471 · REP-004.** [Model size and time](docs/arrival-wire.md#model-size-and-time) bounds the same first physical halt by 802(k+p+q+m)³. The query cancels exactly. Bounded signatures yield cubic time in q+m. Even one player on one state forces cubic time for this scan when m grows. With q+m fixed, either signature component can force arbitrarily long runs.

Lean 4.33.1 completed 1,616 jobs with 13 pre-existing warnings. Kernel replay matched all 1,614 modules. Audit.lean ran 6,676 distinct queries. The independent dependency walk reached 51,881 declarations from 45,747 roots with only propext, Classical.choice and Quot.sound. Measure, Engine, Prefix, Prime, Census, Feed, RowMachine and Ticket compiled and replayed. [Measure](checks/ArrivalMeasure.lean) checks 50 query substitutions and 32 triangular payloads.

**Blocks 1472–1490 · REP-004.** [Model and word interfaces](docs/arrival-wire.md#model-and-word-interfaces) proves the forward result for a pointed explicit CGS without a query on an ordinary input tape plus 30 binary work tapes. The shared table decodes exactly, matches both carriers by alternating bisimulation and is produced within 831(k+p+q+m)³ simultaneous ticks. A separate checked machine validates complete query-bearing words within 767(N+5)⁶ ticks including translation. REP-004 remains partial because of the representation comparison and the reverse machine.

Lean 4.33.1 completed 1,635 jobs with 13 pre-existing warnings. Kernel replay matched all 1,633 modules. Audit.lean ran 6,721 distinct queries. The independent dependency walk reached 52,178 declarations from 46,040 roots with only propext, Classical.choice and Quot.sound. The [implementation](https://github.com/david-arruga/atl-lean-formalization/commit/bd1915c00a35ae32a9f889600dd08e3b59b7900f) and final test snapshot differ only in checks/ArrivalGate.lean. That regression was recompiled and replayed after its last additions. All 29 regressions in [the reproduction list](docs/arrival-wire.md) compiled and replayed. [Gate](checks/ArrivalGate.lean) checks 75 suffix cases, four model traces, malformed encodings, a valid false query and every one-bit mutation of two games, including a three-state game with simultaneous choices and nested temporal operators.

**Blocks 1491–1499 · REP-004.** [f847e9cf](https://github.com/david-arruga/atl-lean-formalization/commit/f847e9cf84cfecaae86005d355bf6f6add11733a). The [selector](docs/listed-ats.md#physical-projection) distinguishes a selected empty field from exhaustion and restores the entire input. A complete valid cursor takes at most 24D+4 tape ticks for D directory bits, given width and encoded actions. See the [verification record](PROGRESS.md#physical-projection).

**Blocks 1500–1510 · REP-004.** [3ffcd898](https://github.com/david-arruga/atl-lean-formalization/commit/3ffcd89846cdb971e4ef2a0210e468c50c9b1437). The [directory machine](docs/listed-ats.md#generating-all-projections) produces the selected fields for every joint profile with the original input restored. Player count and identifier width are supplied. See [checks and limitations](PROGRESS.md#generating-all-projections).

**Blocks 1511–1521 · REP-004.** [f675f7e9](https://github.com/david-arruga/atl-lean-formalization/commit/f675f7e9288a5a6975d4d27339c39cbced5b9efe). The [resolver](docs/listed-ats.md#physical-intersection) checks row validity and emits the correct target fields on success for positive player count. See [checks](PROGRESS.md#physical-intersection).

**Blocks 1522–1538 · REP-004.** [8fa550bb](https://github.com/david-arruga/atl-lean-formalization/commit/8fa550bb2b0673b51b8e60f7f087ea486bfdc884). The [reverse model theorem](docs/listed-ats.md#reverse-model-machine) covers valid inputs. Only the extensional price requires reduction. See [verification](PROGRESS.md#reverse-model-machine).

**Blocks 1539–1558 · REP-004.** [c02fde36](https://github.com/david-arruga/atl-lean-formalization/commit/c02fde36a780a705dee191f174b59cdcfa03ce9c) and [fa4997a8](https://github.com/david-arruga/atl-lean-formalization/commit/fa4997a88f60e1e48ef6938e29ba4dd42658502f). The [literal machine](docs/arrival-wire.md#materializing-every-row) includes both stages. The diagonal separates compact input size from the coordinate price. The [final checks](PROGRESS.md#literal-model-translation) include 1,701 kernel replays, 286 focused axiom queries and the independent dependency walk over 54,404 declarations. The last source revision is fa4997a8. Later documentation commits preserve the Lean tree.

**EQ-006 · 1559–1561.** [e38b1184](https://github.com/david-arruga/atl-lean-formalization/commit/e38b1184f75c610c165b50744fa84d4cb4433107). At most q·r rounds suffice for greatest simulation and bisimulation on a chosen family. [Checks](PROGRESS.md#deletion-rounds).

**EQ-006 · 1562–1569.** [e0fa142f](https://github.com/david-arruga/atl-lean-formalization/commit/e0fa142fe55930eeeb91d3c841d33bde7a2be632). Typed listed inputs now yield checked simulation and bisimulation answers, with an exact number of reply probes. [Checks](PROGRESS.md#materialized-relation-tests).

**REP-004 · 1570–1574.** [10911735](https://github.com/david-arruga/atl-lean-formalization/commit/10911735c53763d9771f9c0e245007c2cad0fc79). Free varying labels defeat any structural bound on self-contained binary outputs. Free players defeat any structural bound on same-signature ATS set size. [Checks](PROGRESS.md#uniform-signature-obstructions).

**EQ-006 · 1575–1582.** [1fcf0294](https://github.com/david-arruga/atl-lean-formalization/commit/1fcf0294c35892efdad73529f6a47397560bd37a). Query-free comparison words decide both modes. Normalization preserves all three results. Selected events have a polynomial bound for a fixed player cap. [Checks](PROGRESS.md#comparison-words).

**EQ-006 · 1583–1588.** [8dec23c1](https://github.com/david-arruga/atl-lean-formalization/commit/8dec23c18b2d84adf76d050bd487092f1078c284). Ordinary serial matching embeds with linear output length. On reduced inputs with varying players this evaluator exceeds every polynomial event bound. [Checks](PROGRESS.md#ordinary-matching-and-growth).

**EQ-006 · 1589–1594.** [5d34d8c9](https://github.com/david-arruga/atl-lean-formalization/commit/5d34d8c98437ca3a0816969a90f412fb38c78fc2). Positive next inclusion with dual operators has an image-finite characterization and a matrix test. A complementary dual can separate fixed-A simulations. [Checks](PROGRESS.md#positive-next-and-dual-operators).

**EQ-006 · 1595–1600.** [a6dabe22](https://github.com/david-arruga/atl-lean-formalization/commit/a6dabe228d220999af39c75f7f049c37c261af3d). One-step source determinacy exactly characterizes uniform complementary dual transfer under identity simulations. The target alone can be turn-based and still fail. [Checks](PROGRESS.md#source-determinacy).

**EQ-006 · 1601–1615.** [c7965e44](https://github.com/david-arruga/atl-lean-formalization/commit/c7965e44019eee4f4a0c97b434d470856414ecfe). On every B-bit input the serial reader first halts within 13B+1 steps and rejects or recovers both bodies and the mask exactly. [Checks](PROGRESS.md#comparison-reader).

**EQ-006 · 1616–1622.** [cbb1d7aa](https://github.com/david-arruga/atl-lean-formalization/commit/cbb1d7aa42e3a8bd7911c35a2e0e9876126161bc). The syntax pass first halts within 2K+55B+7 simultaneous tape ticks on every B-bit word. [Checks](PROGRESS.md#physical-comparison-reader).

**EQ-006 · 1623–1633.** [7acf540f](https://github.com/david-arruga/atl-lean-formalization/commit/7acf540f99114a402368aac32e8d0d2877dd6279). The fixed-cap tape pipeline rejects exactly the no-answer cases and otherwise supplies explicit CGSs and the unchanged mask. [Checks](PROGRESS.md#validation-of-both-systems).

**EQ-006 · 1634–1645.** [010aabc3](https://github.com/david-arruga/atl-lean-formalization/commit/010aabc35b552ea9892f6d83f7262e107eb6264f). The compiled matrix program first stops within four simultaneous tape ticks per program bit. Generating it still needs a machine bound. [Checks](PROGRESS.md#synchronous-matrix-execution).

**EQ-006 · 1646–1648.** [2f362e0d](https://github.com/david-arruga/atl-lean-formalization/commit/2f362e0d86e1105bd64581791f61d54b1955cee1). Two fixed controllers emit a label cell and a lookup instruction with exact clocks. Selecting their input fields and assembling the full program are open. [Checks](PROGRESS.md#restoring-instruction-writers).

**EQ-006 · 1649–1653.** [0ab0af7c](https://github.com/david-arruga/atl-lean-formalization/commit/0ab0af7c39b267336de9289b2631a871dd35f2a4). The row cursor reads a valid explicit game in quadratic tape time and saves three separate reversed streams. No row offsets are supplied. [Checks](PROGRESS.md#separating-explicit-rows).

**EQ-006 · 1654–1660.** [5befa294](https://github.com/david-arruga/atl-lean-formalization/commit/5befa29420c98f74800dffb7fa20160b982a8efc). From a raw comparison word, one bounded machine rejects or prepares both explicit games in forward field order with the original mask. [Checks](PROGRESS.md#parallel-field-preparation).

**EQ-006 · 1661–1669.** [3ca3206d](https://github.com/david-arruga/atl-lean-formalization/commit/3ca3206dec5936e7a1a58ddcf74b73778523d3ad). One physical pipeline rejects invalid words or writes exactly the initial program through its first barrier. Generating the update sweeps and the final lookup remains open. [Checks](PROGRESS.md#initial-matrix-from-raw-input).

**EQ-006 · 1670–1675.** [b6339325](https://github.com/david-arruga/atl-lean-formalization/commit/b6339325e5116a3f192f212b463c72c08c6f2fe0). The initial program now survives four parallel binary-to-unary conversions. Both points and all destinations are available in canonical order. [Checks](PROGRESS.md#unary-state-fields).

**EQ-006 · 1676–1679.** [0467a6a5](https://github.com/david-arruga/atl-lean-formalization/commit/0467a6a5aa0add4b97aa1b43c202c3fde1d940ef). Two stable filters recover the proposal list exactly. A three-player game refutes contiguous splitting even at the level of one strategic step. [Checks](PROGRESS.md#stable-coalition-grouping).

**EQ-006 · 1680–1688.** [72470a6f](https://github.com/david-arruga/atl-lean-formalization/commit/72470a6ff3eeb301bd3f329097e246251c0e78c6). A finite controller writes the ordered groups, restores the mask and consumes exactly one row of unary destinations, with a quadratic bound in the framed input. [Checks](PROGRESS.md#physical-grouping-of-a-row).

**EQ-006 · 1689–1698.** [84e729cc](https://github.com/david-arruga/atl-lean-formalization/commit/84e729cc164f00ff9eea1a545a0a981c9c5e5d09). The raw pair driver now supplies both ordered proposal tables, point fields and the VM label prefix. Row grouping has a quartic clock and quadratic output size in explicit game bits. [Checks](PROGRESS.md#physical-menus-from-comparison-words).

**EQ-006 · 1699–1703.** [2d8e8b93](https://github.com/david-arruga/atl-lean-formalization/commit/2d8e8b931824657b7d10f1ca61cdb2b5e3a9792d). The lookup writer now handles two live response fields with arbitrary suffixes in either orientation. Static loops compile to a finite physical control. [Checks](PROGRESS.md#framed-matrix-reads).

**EQ-006 · 1704–1712.** [8e7f9e26](https://github.com/david-arruga/atl-lean-formalization/commit/8e7f9e26c457eab7c70de5e42035cf7d2174de0d). The four menu loops write exactly the VM test in either orientation, restore both menus and arbitrary tails, and have a uniform polynomial clock. [Checks](PROGRESS.md#nested-move-tests).

**EQ-006 · 1713–1720.** [8aeca592](https://github.com/david-arruga/atl-lean-formalization/commit/8aeca592dcafe758baf8077bad77b29dc729430e). A complete row-major sweep now emits exactly one update followed by a barrier, preserving both menu tables and the matrix stride. [Checks](PROGRESS.md#physical-comparison-stage).

**EQ-006 · 1721–1731.** [500b1a11](https://github.com/david-arruga/atl-lean-formalization/commit/500b1a11f4902a05386b526159d1dd0ffafe92ee). The full comparison driver decides both modes on raw words with a polynomial first-halt bound for each fixed player cap. The actual clock has no polynomial bound uniform in that cap. [Checks](PROGRESS.md#physical-decision-and-cap-separation).

**EQ-006 · 1732–1738.** [94fb2c92](https://github.com/david-arruga/atl-lean-formalization/commit/94fb2c92b1fcfb91818f9653bc2a0a57dedbc0ef). One labelled graph encodes the finite claim game for both simulation and bisimulation. Branch tags and graph vertices now have explicit bijective numberings. Hardness at each positive player cap remains conditional on a log-space writer. [Checks](PROGRESS.md#claim-games-for-both-comparisons).

**EQ-006 · 1739–1743.** [35924af2](https://github.com/david-arruga/atl-lean-formalization/commit/35924af2964f4bdd8733342c741119198b4b8d0b). The numbered pair now has an unconditional presentation and a reduction theorem for both modes at every positive cap. Label width, vertex count and total outdegree are quadratic in H+1 for a fixed source signature. The full word has a quartic upper bound. [Checks](PROGRESS.md#numbered-comparison-words).

**EQ-006 · 1744–1756.** [02153f97](https://github.com/david-arruga/atl-lean-formalization/commit/02153f972518b26fcabab9fc49d25d112cffb359). The sequential stream agrees with the full word. A blank-tape logarithmic-space transducer now emits the preamble and all three root rows. [Checks](PROGRESS.md#root-row-writer).

**EQ-006 · 1757–1775.** [c4887c1b](https://github.com/david-arruga/atl-lean-formalization/commit/c4887c1b728c77a6024c7e6553db15382995fb56). A blank-tape logarithmic-space transducer now emits all state rows and every root tag in the left table. The first unprinted vertex is the left Win pin. [Checks](PROGRESS.md#state-rows-and-root-tags).

**EQ-006 · 1776.** [b5472bbb](https://github.com/david-arruga/atl-lean-formalization/commit/b5472bbbac764963dc2feb65559f284aa6e6c27d). The seven-register transducer emits the two terminal tag triples in the left table and stops at the first claim tag. Each indexed question selects its own right pin. [Checks](PROGRESS.md#terminal-tags).

**EQ-006 · 1777.** [842e8b8e](https://github.com/david-arruga/atl-lean-formalization/commit/842e8b8ed56d78d2cae9089fbc8c3135acc0edfe). At any time-zero pair, SeedTags.run emits all claim tags at that address from a single input inspection. The complete prefix still ends after the terminal tags. [Checks](PROGRESS.md#time-zero-claim-tags).

**EQ-006 · 1778–1779.** [982f3f28](https://github.com/david-arruga/atl-lean-formalization/commit/982f3f28995ad5c17ce8160e1580002dd0e65db3). The seven-register prefix covers all initial claim tags. Positive-time claims have a checked schedule and pin addresses. Their physical writer remains open. [Checks](PROGRESS.md#initial-sweep-and-positive-claims).

**EQ-006 · 1780–1786.** [1b5fba45](https://github.com/david-arruga/atl-lean-formalization/commit/1b5fba45ee0e22a7098ec6388ed66e722e67730c). ChallengeTags.prefix_space reaches the end of the left table. SecondTable.frame_run emits the separator, unary vertex count and right start index from the restored bank. Composition with the second table remains open. [Checks](PROGRESS.md#left-table-and-right-frame).

**EQ-006 · 1787–1792.** [9b74b7a7](https://github.com/david-arruga/atl-lean-formalization/commit/9b74b7a7708c79d2da9a1662f67c6901d1201075). The full comparison writer is logarithmic in space. Both modes are P-hard exactly at positive player caps. A finite two-pass program now compiles to a one-tape machine with an exact time bound. Instantiating that compiler for the comparison pipeline remains open. [Checks](PROGRESS.md#comparison-hardness-and-finite-sweeps).

**EQ-006 · 1793–1797.** [85a14605](https://github.com/david-arruga/atl-lean-formalization/commit/85a14605810d13c2f5a2729aef35258611b6d9a4). The one-tape postfix evaluator halts within 64(m+2)² ticks on every m-bit program. Its bit agrees with Related on generated code for legal comparisons. Generation from raw pair input remains open. [Checks](PROGRESS.md#routed-stacks-and-postfix-evaluation).

**EQ-006 · 1798–1805.** [55bcf4c6](https://github.com/david-arruga/atl-lean-formalization/commit/55bcf4c648f5b384d71c20258bff43b448243d79). On any reversed m-bit program the one-tape loader and evaluator halt within 100(m+2)² ticks. The twenty-lane writer emits a full comparison cell and advances its column. The loop and the raw input generator remain open. [Checks](PROGRESS.md#loading-and-writing-comparison-cells).

**EQ-006 · 1806–1811.** [556eafe0](https://github.com/david-arruga/atl-lean-formalization/commit/556eafe0c184d000cc2d377ec2321637a6ecb44b). The 23-lane controller decides the comparison from prepared menus, seed bits, the round count and the two query headers. Both modes have a proved first answer and an exact sweep count. EQ-006 remains partial on raw input. [Checks](PROGRESS.md#comparison-from-prepared-tables).

**EQ-006 · 1812–1815.** [0394a5ca](https://github.com/david-arruga/atl-lean-formalization/commit/0394a5ca136035271af8943d8f770e20afdc4389). The 23-lane controller now starts at the indexed output. Its clock is polynomial at each fixed player cap. Producing the indexed output from arbitrary raw words remains open. [Checks](PROGRESS.md#comparison-from-the-indexed-output).

**EQ-006 · 1816–1823.** [b6853d58](https://github.com/david-arruga/atl-lean-formalization/commit/b6853d58749a864c7bdc4fdae2c243a59fe2e9cb). The 43-lane finite controller starts from labels, binary fields, rows and the reversed mask. Validation and unpacking remain outside this suffix. [Checks](PROGRESS.md#comparison-from-label-streams).

**EQ-006 · 1824–1832.** [4aea4300](https://github.com/david-arruga/atl-lean-formalization/commit/4aea4300c38d59b1b3517a51973c097dfe078162). For each fixed player cap both word languages belong to P. They are P-complete exactly for positive caps. The independent replay and source review for the catalogue are in progress. [Checks](PROGRESS.md#fixed-cap-comparison-on-arbitrary-words).

**Inventory after block 1832.** 118 unique IDs with 5 definitions, 91 proved, 6 partial and 16 open. EQ-006 and REP-004 remain the two partial priority targets.

**EQ-006 · 1833–1835.** [ad3e7a45](https://github.com/david-arruga/atl-lean-formalization/commit/ad3e7a453415a2c6a5df6b174bfa34032c2d0662). The fixed-cap classification covers all words. The same legal one-player pair witnesses both reductions. The cap separation concerns the specified machines.

**REP-004 · 1836.** [292fde62](https://github.com/david-arruga/atl-lean-formalization/commit/292fde62d168821957b1c8bdc10f325f62b8b78a) and [177f0277](https://github.com/david-arruga/atl-lean-formalization/commit/177f02773dd557d63b086485b059822be3a07b46). Local references recover the exact listed row even with repeated successors. Counting the two reference layers gives a tight bit bound. The physical literal writer and its diagonal obstruction remain unchanged.

**DED-016 scope · 1837.** [f09c4e8d](https://github.com/david-arruga/atl-lean-formalization/commit/f09c4e8dbb049512af6326d3229babd5a3f3afa9) and [44097dcf](https://github.com/david-arruga/atl-lean-formalization/commit/44097dcf757a2ec4e046d62f2adb3201571e5bed). Every finite fragment is realized in a numbered finite game. The entire theory has no pointed model, including on infinite carriers. The initial segments have sharp finite model sizes.

**Reuse candidates · 1838–1839.** [Stable quotients](docs/quotient-models.md) preserve and reflect every classical ATL formula without requiring equal action names or finite carriers. [Scheduled witness size](docs/scheduled-size.md) transports the existing closure and type bounds to the satisfying state in the constructed model. The atom diagnostic checks the empty-agenda fallback. Neither result changes the catalogue inventory.

**Independent finite check.** [53848aae](https://github.com/david-arruga/atl-lean-formalization/commit/53848aae63ad3f7440d6db367a3ac49d02db0edd) compares the executable checker with direct action paths on all 17,626 pointed tables through three states for one player, two actions and one atom. The public Lean sources are unchanged since [177f0277](https://github.com/david-arruga/atl-lean-formalization/commit/177f02773dd557d63b086485b059822be3a07b46).

**Inventory after block 1837.** 118 unique IDs with 5 definitions, 92 proved, 5 partial and 16 open. Eleven of the twelve initial priority targets are proved. The five partial entries are REP-004, REP-006, SAT-012, SAT-025 and SAT-029.

**REP-004 · 1840–1846.** The semantic [row pass](ATL/Encoding/ArrivalCommonPass.lean) at 1840 is now implemented. Blocks 1841–1842 settle the physical scan, counters, reversals and whole-word writer. Blocks 1843–1844 compose it with Gate and give an ordinary tape endpoint. Blocks 1845–1846 give the complete ordinary finite graph, sharp overhead and [compact bit obstruction](ATL/Encoding/ArrivalCommonFloor.lean). The canonical word requires at least m·indexWidth(q+m) bits. No bound of order q²m holds for this layout even at fixed signature. The extensional size comparison remains qualified.

**REP-004 · 1847–1855.** Both recovered commits from 1847 were reviewed and integrated. [Current results](docs/minimum-and-readout.md) include the normalized matching equivalence, a sharp destination motion bound, an online copier, exact plain and compact bit accounting and a physical projection to the row pass. None of these bounds quantifies over arbitrary bisimilar targets.

**REP-004 · 1856.** [f6921222](https://github.com/david-arruga/atl-lean-formalization/commit/f69212224b11a124c106cbf43f2af84411ddfb83) integrates the original six-file recovery and the [physical row](ATL/Encoding/ArrivalCommonRadixRow.lean). [Blocks.emit_eq](ATL/Encoding/ArrivalCommonBlocks.lean) covers the exact typed list. [RadixRow.row_difference](ATL/Encoding/ArrivalCommonRadixLedger.lean) separates operand preparation from the cost of the prepared row.

**REP-004 · 1857.** [b208f76f](https://github.com/david-arruga/atl-lean-formalization/commit/b208f76f8a26ab8299fb2b756e72cc2ffcdff190) includes exactly the three recovered files from 597fe84f plus public integration, request generation, shared selection and label entry. [Evidence](docs/radix-extraction.md) · [session](sessions/20261224T020656-b8eaaecb.json).

**REP-004 · 1858.** [cb591ece](https://github.com/david-arruga/atl-lean-formalization/commit/cb591ece98d1ff2b071ede7fa3da6ada861eac2a) integrates the seven recovered files and the bare-to-dictionary first halt. [Evidence](docs/radix-driver.md) · [Session](sessions/20261224T030734-07cb3daf.json).

**REP-004 · 1859.** [e0d0fab9](https://github.com/david-arruga/atl-lean-formalization/commit/e0d0fab99ef5f001a2b12d0410976fb15ad1610e) integrates the restoring target scan, preamble, dictionary, first halt, output identification, exact ledger and joint bounds. See the [measure comparison](docs/rep004-correspondence.md) and [session](sessions/20261224T050912-7a424306.json).

### Next block

**Phase I · Decision after ATL27-08.** First compare remote main with the verified inputs above and inspect the [latest record](sessions/20261227T181856-1649774a.md). Recover any later interrupted work before proceeding. No proof input or unverified candidate is outstanding at this closure. The one-variable review is complete. There is no missing lemma for SAT-022 or SAT-023 under the stated conventions.

### Handoff for the next session

1. Keep the [six remaining entries](docs/phase-one-priorities.md#inventory-by-next-decision) conditional. REP-004, REP-005 and SAT-020 await evidence for a specific source reading. MC-012, MC-013 and SAT-031 are alternative routes needing a reason to activate. Do not count them as six missing core theorems.
2. Before another proof series, decide whether to retain those qualifications and authorize independent review under Phase II, or nominate new evidence for a particular Phase I gap. This record leaves the phase unchanged.
3. If independent review is authorized, a concrete first check is [Sparse.Reader.domain](ATL/Complexity/SparseRuns.lean). For every positive k and word w, reading the translated word must equal mapping Sparse.target over the original parse, even on malformed input. Check [Sparse.Reader.hardness](ATL/Complexity/SparseRuns.lean) for a single table before all words and [Block.compose_pre](ATL/Satisfiability/BlockPlans.lean) for observations of states alone. These are existing proof obligations to challenge, not new open theorems.

The [guard counterexample](docs/atl27-08.md#a-limit-of-the-attachment-argument) is specific to a direct adaptation. It does not change the attribution policy for the journal version. Keep both thesis projects and the deferred EQ-006 investigation separate.

**REP-004.** The [matrix](docs/rep004-acceptance.md) and [cost tests](docs/rep004-cost-tests.md) settle the conditional statements. Reopen for a specific hypothesis or evidence about prices, preprocessing and required output. The stronger estimate for the particular construction on p. 20 is independent of the two existence claims. A failure of a fixed schedule alone gives no universal lower bound.

Preserve [source determinacy](docs/coalition-refinement.md#source-determinacy) for the complementary dual test. No remaining proof is needed for the three coverage candidates.

### What remains after encoding

- **Indexed implementation follow-up.** The [product theorem](docs/ahk52.md) settles MC-005 in the indexed model. Keep the previous concrete stack proposal available as an independent refinement. Pop the parent before installing children right then left, use [the sharp bound](docs/compiler-stack.md), and check both binary skews and mask copies. A physical implementation must also account for reserving banks and binding handles. For benchmarks use the [terminal-state match](docs/label-addressing.md#native-access-experiment).
- **Beyond the core.** Follow the [remaining inventory](ROADMAP.md#core-checkpoint). SAT-025 transfers arbitrary finite serial AX/AG instances in polynomial time. SAT-029 now matches the recurrence to a counted execution. SAT-030 now includes the indexed clock. MC-009 uses a single row. The two one-letter comparisons now have timed writers.
- **Shared and independent work.** The [machine plan](docs/machine-choice.md) uses the verified local rule in MC-007. SAT-011 uses it in both semantic directions. Keep the [other comparisons, routes and tests](ROADMAP.md#dependency-map) visible. The license decision and access to the original FOCS text and cited Coq archive are still outstanding.

### Handoff procedure

At the start of a session, compare the current main tip with the published baseline above. Inspect intervening changes, including any unrecorded Lean edits. Follow the newest explicit user instruction. Treat historical notes below as context only.

At each block boundary, update this opening section as one unit. For substantive proof choices, keep [the rationale](docs/research-decisions.md) current with the motivating gap, reusable results and limitations. Record the date, scope and changes to it, checked source revision, last settled claim and assumptions, verification actually run, unfinished work or blockers, and the next concrete action with acceptance criteria. For interrupted work, identify the branch and last safe revision and mark unverified work explicitly. Use Git history to recover earlier pairs of scope and progress.

Before promoting a claim, check the primary source and distinguishing cases, build, replay and inspect dependencies using the [audit instructions](docs/audit-2026-12-13.md#reproduction). Keep [progress](PROGRESS.md), [catalogue](THEOREM_CATALOGUE.md), [roadmap](ROADMAP.md) and [architecture](ARCHITECTURE.md) consistent. Close each manually requested block with evidence and the next pending step.

---

## Earlier project notes

[Short-circuit matching counts](ATL/Satisfiability/MatchingCost.lean) bound the number of compatibility tests per witness cell and per parent next test. Both instrumented Boolean results agree with the executable elimination primitives.

[Tabulated witness layers](ATL/Satisfiability/Witness.lean) compute all candidate answers for one eventuality bottom up. [Elimination](ATL/Satisfiability/Elimination.lean) builds a table once per distinct request in each round. Each vector agrees pointwise with the witness semantics. For R candidates, R layers perform R² logical cell updates per request.

[Elimination truth lemma](ATL/Satisfiability/EliminationTruth.lean) equates every closure formula with its label in every scheduled state. A surviving occurrence of the root yields a satisfying state in the finite scheduled model. The Boolean test accepts exactly the satisfiable inputs on the supplied finite signatures. [Scheduled fulfillment](ATL/Satisfiability/ScheduledFulfillment.lean) proves both temporal clauses across the waiting and active phases.

[Scheduled model](ATL/Satisfiability/ScheduledModel.lean) pairs a surviving label with a finite cyclic clock. Every closure eventuality starts a full witness block within one cycle from any clock value. All states meet their signed next obligations against the same global transition table.

[Witness-guided transitions](ATL/Satisfiability/WitnessStep.lean) complete one witness node to a total CGS move table. At a live typed parent all next obligations hold. For a pending goal, every required signed profile reaches a matching index whose witness height decreases.

[Combined elimination](ATL/Satisfiability/Elimination.lean) checks every candidate against the same family for one-step compatibility and for every until and negated-always request it contains. The executable iteration yields a fixed sublist of local types after at most one strict deletion round per initial candidate. Every model state remains represented. Absence of the root from all survivors certifies unsatisfiability.

[Semantic witness preservation](ATL/Satisfiability/SemanticWitness.lean) proves that each represented state passes the witness tests for its true positive until and negated always requests when every state of the model has a candidate representative. Fixed-point induction and safety coinduction allow infinite state and action spaces.

[Finite eventuality witnesses](ATL/Satisfiability/Witness.lean) decide positive until and negative always witness existence in a supplied family of candidate labels. A layer adds a goal leaf or an internal label whose required voting profiles all admit a matching child of lower height. The layer at the number of candidate labels already detects every finite witness.

[Semantic preservation](ATL/Satisfiability/Preservation.lean) gives each signed profile a matching successor in the original model. If the candidates represent every immediate successor of a state, its type passes the executable one-step test. Every state of every model remains represented after any finite number of one-step pruning rounds.

[One-step CGS realization](ATL/Satisfiability/OneStepGame.lean) gives each player two digits per next slot and one additional legal digit. A modular reply works against arbitrary legal moves of a proper coalition. The executable test survivesNext enumerates every legal profile. If it accepts a parent type, the selected candidate types realize all signed next obligations at the root. With zero slots each player has one action and the search takes the first candidate.

[Matching successor search](ATL/Satisfiability/MatchingSearch.lean) indexes exactly the signed next pairs in the closure. For each supplied profile the finite search succeeds precisely when a matching child exists among the candidates. Searching the full local type enumeration covers all locally consistent labels up to membership.

[Voting profiles](ATL/Satisfiability/Voting.lean) implement the partial refutation function for proper coalitions and the matching conditions M1–M2 for an indexed family of next formulas. Every assignment of positive votes within a proper coalition extends to the requested negative slot. Grand-coalition negative obligations constrain every matching successor.

[Signed next obligations](ATL/Satisfiability/SuccessorType.lean) check a proposed finite transition table and successor labels. Genuine state types satisfy the conditions on arbitrary state spaces. For locally consistent parent labels, compatibility determines the truth value of every next formula in the closure. [One-step realization](ATL/Satisfiability/OneStepGame.lean) supplies a table for a passing typed parent. [Scheduled transitions](ATL/Satisfiability/ScheduledModel.lean) handle global progress.

[Local types](ATL/Satisfiability/LocalType.lean) enumerate exactly the subsets satisfying T1–T4 of Definition 4.2, up to membership. The truth set of any state restricted to the closure is a type. The initial enumeration has at most two to the power of four times the formula node count entries.

[Type-elimination closure](ATL/Satisfiability/TypeClosure.lean) enumerates the least closed set on raw input syntax. Its duplicate-free list has at most four entries per original syntax node.

The [finite CTL reduction](ATL/Satisfiability/CTLReduction.lean) preserves and reflects satisfiability and preserves the formula payload size at one player. The [complexity note](docs/satisfiability-complexity.md) distinguishes the upper bounds for fixed and varying agent signatures and records the remaining lower-bound obligations.

[Finite satisfiability decision](ATL/Satisfiability/Decision.lean) returns either an accepted pointed model or an accepted Hilbert refutation. Each finite stage searches the two kinds of evidence. Fair enumeration and finite completeness prove termination for nonempty finite player and atom signatures. The exhaustive procedure establishes decidability without a complexity bound.

[Hilbert certificates](ATL/Satisfiability/Certificate.lean) check all axiom schemata and inference rules. Every derivation has an accepted certificate. For a finite signature with at least one player and a designated atom, absence of a finite model is equivalent to existence of an accepted certificate for ¬f.

[Propositional tautology checking](ATL/Satisfiability/Tautology.lean) decides the exact TAUT side condition on explicit formulas. Each distinct atom or entire modal subformula receives one Boolean value in a row of the truth table.

[Finite-stage witness search](ATL/Satisfiability/Search.lean) enumerates candidate data and returns a pointed model on success. Every sufficiently large stage succeeds on a satisfiable input. A failed stage only exhausts its own finite search space.

[Explicit candidates](ATL/Satisfiability/Candidate.lean) store a root, Boolean labels, action menus and finite transition rows. Every pointed finite CGS admits such a representation with the same states, action indices and transition function. Candidate acceptance characterizes finite satisfiability.

The [finite formula input](ATL/Satisfiability/Input.lean) represents each coalition by a vector of membership bits. Decoding after encoding recovers the original formula. An explicit formula is finitely satisfiable exactly when some pointed finite CGS passes its Boolean candidate check.

[Guarded strong until](ATL/Model/NumberedUntil.lean) now uses one indexed reachability run on a CGS whose transitions loop wherever the guard fails. The target still wins immediately. The reduction preserves the number of transition-table entries.

`numberedSafe_correct` identifies safety in the original CGS with exclusion from the responder’s attractor to unsafe original states. The proof uses determinacy in the turn-based arena for the original coalition. One indexed run suffices, with the same event bounds as reachability.

For a numbered graph with V vertices and E edge occurrences, `solve_work` proves that queue pops equal V plus incoming visits, and that visits are at most E. For the coalition move arena, `numberedReach_work` gives at most 2m visits and 4m pops, counting m full profiles across original states. The [cost note](docs/semantica/coste-evaluador.md) describes the list searches in vertex numbering separately from these verified event counts.

The [indexed worklist](ATL/Game/IndexedWorklist.lean) uses counters for both existential and universal vertices. Each expansion updates counters and queues incoming occurrences in one traversal. The expansion trace is duplicate-free, and the final marks agree with the reference attractor. The [numbered move arena](ATL/Model/NumberedArena.lean) assigns finite identifiers to original states and pending proposals and transports the computed answer to strategic reachability in the concurrent game. The overall running-time theorem remains open.

**Translation progress.** The README and the new documentation are in English. Earlier Spanish notes and historical checkpoint entries remain to be translated.

Sobre vértices `Fin n`, los [índices y contadores](ATL/Game/AttractorCounters.lean) conservan la multiplicidad de la lista de aristas de entrada. Tras cualquier secuencia de marcas, el contador de cada origen es el número de aristas salientes cuyo destino sigue sin marcar. Una marca repetida deja intacto el estado. `universal_eligible` enlaza el test de cero con la regla universal de la implementación de referencia. The [worklist proof](ATL/Game/IndexedWorklist.lean) bounds propagation events. Total running time still requires a representation cost model.

El [atractor por propagación](ATL/Game/Attractor.lean) tiene un conjunto de vértices aún sin marcar y una lista de trabajo. Cada marca nueva vuelve a poner en la lista los predecesores del vértice marcado. La prueba conserva dos invariantes: toda marca se justifica por alcanzabilidad y todo vértice elegible sin marcar está programado. Cuando se vacía la lista, la inducción de U identifica las marcas con la región ganadora. En la arena de propuestas y respuestas, `attractorCheck_correct` transporta el resultado al CGS original. La implementación de referencia usa listas, igualdad decidible de nodos y búsquedas por filtrado de aristas. La cota temporal lineal requiere un análisis adicional.

El [recuento de la arena finita](ATL/Model/FiniteMoveArena.lean) usa como unidad una entrada de la tabla de transición de AHK. Cada perfil aporta la arista de propuesta y la arista de resolución. Lean verifica que la lista con repeticiones tiene longitud 2m y que su pertenencia equivale a la relación de aristas del juego semántico. Existen enumeraciones sin repeticiones de todos los nodos y todas las aristas con a lo sumo 2m elementos cada una. La cota es de tamaño de grafo.

La [proposición 5.1 de AHK](ATL/Game/MoveArena.lean) se demuestra directamente con las nociones de alcanzabilidad y seguridad del paquete. En el juego de dos jugadores, uno elige una jugada legal de la coalición A y el otro elige un sucesor compatible. El nodo intermedio contiene el estado de origen y la jugada. Para F, el objetivo solo se cumple en estados originales. Para G, la propiedad se admite también en todo nodo intermedio. El teorema para U fuerte extiende la guarda a esos nodos y reserva el objetivo para los estados originales. Las pruebas comparan regiones ganadoras desde estados originales y admiten objetivos arbitrarios de estados. [Fuente primaria, §5.1](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=24)

El [análisis de coste](docs/semantica/coste-evaluador.md) vincula el número de consultas de una búsqueda con el producto de acciones legales. `cpreStats_spec` prueba el acuerdo con `cpreBool` y la cota local. El presupuesto global de consultas se deriva en la documentación por composición de rondas. La cota temporal de AHK, teorema 5.2, usa la reducción de la proposición 5.1 y algoritmos lineales para los juegos resultantes.

El [evaluador booleano](ATL/Model/FiniteCheck.lean) utiliza la gramática original y recibe decisiones de pertenencia para las coaliciones presentes en la fórmula y de verdad para la valoración atómica. `FiniteCGS.check_correct` identifica cada respuesta con la semántica clásica de estrategias y caminos, también bajo anidamiento. En el [juego de los bits](ATL/Examples/MatchingBits.lean) se calculan las cinco respuestas para U con un objetivo G, tanto con la gran coalición como con un solo jugador.

El [predecesor ejecutable](ATL/Model/FinitePredecessor.lean) enumera los movimientos legales de cada lado por separado. Fijada una elección de la coalición, se comprueban todas las respuestas del complemento antes de aceptar esa elección. El teorema `FiniteCGS.cpreBool_correct` prueba ambas direcciones para cualquier tabla finita y predicados booleanos de pertenencia y objetivo. En los dos bits, el cálculo para la igualdad desde el estado inicial devuelve falso para la coalición vacía y cada jugador por separado, y verdadero para ambos juntos.

## Revisión de fundamentos frente a AHK

| Pasaje | Declaraciones contrastadas | Cobertura |
|---|---|---|
| §§3.1–3.2, gramática y semántica | `Formula`, `Model.Satisfies`, `Game.outcome_iff_exists_profilePlay` | Las seis construcciones y la cuantificación sobre caminos inducidos por estrategias. |
| §4.1, figura 3, X | `Model.satisfies_next_iff_cpre` | Predecesor estratégico sobre perfiles legales. |
| §4.1, figura 3, G y U | `Game.safe_iff_layer`, `Game.reachUntil_iff_layer`, `Model.region_eq_satisfies` | En estados enumerados, la evaluación por regiones con q rondas por modalidad coincide con la satisfacción para toda fórmula. La implementación usa predicados en Prop. |
| §6.1, prueba del teorema 6.1 | `Game.safe_unfold`, `Game.safe_of_invariant`, `Game.reachUntil_unfold`, `Game.reachUntil_induction` | Ecuaciones y extremalidad de los puntos fijos. La traducción sintáctica a AMC y la separación expresiva del teorema son resultados distintos. |

La prueba de estabilización cuenta estados eliminados para G y añadidos para U. La cota limita las rondas, independientemente del coste de representar una región o examinar perfiles. [AHK, figura 3](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=20) · [Evaluación Lean](ATL/Model/FiniteRegions.lean)

## Acuerdos de alcance

El producto es una biblioteca Lean independiente, de acceso público y licencia abierta, con explicaciones, fuentes, ejemplos importables e instrucciones reproducibles dentro del repositorio. La referencia de «ATL clásica» es Alur, Henzinger y Kupferman (JACM, 2002). Las clases de modelos o lenguajes distintos deben identificarse explícitamente. Path1 y Path2 pertenecen a otros proyectos activos. Solo se consultan para responder preguntas concretas, citando la revisión leída.

La prioridad es caracterizar con precisión la sintaxis, la semántica y las leyes de ATL clásica. El model checking y la decisión de satisfacibilidad se abordarán como aplicaciones con justificación y formalización propias. Una demostración de completitud puede usar la existencia de un modelo sin tener que implementar un procedimiento de decisión.

La cobertura se evaluará respecto a enunciados identificados de ATL clásica sobre CGS síncronos con información perfecta. ATL* es una extensión relacionada y queda fuera del plan de formalización. Si un resultado de frontera exige una comparación, se identificará el enunciado y su dependencia concreta. El testigo de separación de release ya está enunciado sobre ATL clásica y objetivos de caminos. El [catálogo de fundamentos](README.md#foundations-and-derived-operators) reúne las convenciones y sus declaraciones públicas.

AHK §3.2 (p. 686) motiva el dual estratégico por imposibilidad de evitar un objetivo. La [formalización](ATL/Model/StrategicDual.lean) verifica el orden de cuantificación y sus abreviaturas X, G, F y R. La negación del testigo finito de LMO proporciona una instancia de U bajo el dual sin fórmula equivalente en ATL clásica. La [sustitución semántica](ATL/Model/Substitution.lean) admite átomos de tipos distintos y conserva el juego. La [admisibilidad deductiva](ATL/Deduction/Substitution.lean) reutiliza corrección y completitud para firmas finitas con agente y átomo base.

Para cualquier objetivo de caminos, los [dos órdenes de cuantificación](ATL/Model/StrategicDual.lean) se caracterizan sobre el mismo camino inducido por el perfil. En el [juego de los bits](ATL/Examples/MatchingBits.lean), para cada estrategia del primer jugador existe una estrategia del segundo que produce bits distintos, y ninguna estrategia del segundo lo consigue frente a todas. La elección del testigo depende de la estrategia propuesta; las jugadas siguen siendo simultáneas.

El [criterio de reemplazo](ATL/Model/Replacement.lean) caracteriza la intercambiabilidad en todos los contextos con vocabulario original y un marcador. Basta la coincidencia en los estados alcanzables desde la raíz; la necesidad se prueba con la modalidad universal aplicada a una equivalencia. Es una consecuencia de la semántica y la invariancia ya verificadas. La [regla deductiva](ATL/Deduction/Substitution.lean) transporta una equivalencia derivable bajo cualquier contexto en las firmas finitas del cálculo. El [interruptor](ATL/Examples/Switch.lean) muestra por qué la coincidencia exclusivamente en la raíz es insuficiente.

El [submodelo generado](ATL/Model/Generated.lean) restringe el tipo de estados al menor dominio cerrado bajo perfiles legales que contiene la raíz. La inclusión es una bisimulación alternante; también se preserva y refleja la alcanzabilidad entre estados retenidos. La raíz alcanza internamente a todos los estados del submodelo. Los resultados admiten modelos infinitos y estrategias sobre historias.

El [despliegue de un CGS dado](ATL/Model/Unfolding.lean) conserva la información observada en la semántica de AHK §3.2. Todos los nodos son alcanzables, la raíz carece de predecesores y cada hijo tiene un único padre. La proyección cubre exactamente los estados alcanzables del juego original. Cada ejecución legal de estados se levanta de manera única desde un nodo con el último estado apropiado. La prueba de invariancia de fórmulas usa la bisimulación por proyección.

La [correspondencia de estrategias](ATL/Model/UnfoldingStrategy.lean) identifica desde la raíz los resultados de cada estrategia con las proyecciones de los resultados de su versión posicional en el árbol. La extensión inversa usa acciones legales arbitrarias fuera de las historias legales de esa raíz y recupera exactamente la estrategia del árbol al volver a desplegarla. El teorema para objetivos de caminos admite juegos infinitos. El [interruptor](ATL/Examples/Switch.lean) separa las estrategias posicionales del juego original de las posicionales en el árbol para un objetivo con dos plazos distintos.

La [composición de estrategias](ATL/Game/StrategyUnion.lean) extiende la superaditividad de un paso a dos objetivos arbitrarios de caminos. El teorema sobre estrategias concretas admite coaliciones con miembros compartidos si las elecciones de estos coinciden en cada historia. La inclusión de ejecuciones puede ser estricta, como prueba el [juego con sucesores compartidos](ATL/Examples/MergedOutcomes.lean). La unicidad del perfil en cada transición del camino basta para recuperar la equivalencia.

El [perfil estratégico completo](ATL/Game/StrategyProfile.lean) produce una única ejecución desde cada raíz. Para una estrategia F fija y cada camino compatible, se elige por paso un perfil que respeta F y produce el sucesor observado. La estrategia rival usa el número de estados ya visitados y el estado actual para repetir sus componentes. Así, cuantificar sobre caminos compatibles equivale a cuantificar sobre estrategias del complemento, incluso cuando varios perfiles producen el mismo sucesor.

## Evidencia disponible

| Tema | Estado y evidencia |
|---|---|
| Clase de modelos | [FiniteCGS](ATL/Model/FiniteCGS.lean) representa la tupla finita de AHK §2.1 mediante índices `Fin` y da su interpretación `toModel`. Goranko y van Drimmelen, observación 2, admiten estados infinitos para el despliegue en árbol y relacionan satisfacibilidad con el caso finito mediante la propiedad de modelo finito. |
| Lenguaje | [La sintaxis Lean](ATL/Formula.lean) recoge las producciones de AHK §3.1. [La satisfacción](ATL/Semantics.lean) interpreta X en el índice 1, G en todos los índices desde 0 y U con un testigo finito por camino y una guarda estrictamente anterior. Los tipos admiten la especialización a los conjuntos finitos de AHK. Para la diferencia de expresividad al añadir release bajo cuantificación estratégica, véase Laroussinie, Markey y Oreiby, teorema 4.3. |
| Dominio de las estrategias | [Restricción y extensión](ATL/Game/LegalHistory.lean). La restricción a historias legales conserva exactamente las ejecuciones compatibles. La extensión recupera la estrategia legal en cada historia de su dominio. La equivalencia de garantías vale para todo objetivo de caminos. |
| Localidad de X | [Demostración en papel](docs/semantica/localidad-de-X.md) contrastada con AHK §3.2, p. 686, y Goranko–van Drimmelen §2.3, defs. 5–8. En Lean, la equivalencia para todo predicado objetivo está verificada en `ATL.Game.strategic_next_iff_cpre`. `ATL.Model.satisfies_next_iff_cpre` aplica el resultado al conjunto de verdad de cualquier subfórmula. |
| G, U y decisión finita | [Pruebas en papel y ejemplo calculado](docs/semantica/puntos-fijos-G-U.md). Mayor punto fijo para seguridad, menor punto fijo para hasta fuerte, estrategias posicionales testigo y terminación sobre modelos finitos. Contraste exhaustivo adicional en modelos de dos estados. [Lean verifica el mayor punto fijo de G](ATL/Game/Always.lean) mediante la ecuación de despliegue y la inclusión de todo conjunto posfijo. [Lean verifica el menor punto fijo de U en los CGS finitos](ATL/Model/FiniteUntil.lean), la estabilización de las capas a más tardar en la capa q y una estrategia posicional común a toda la región ganadora, con plazo q para q estados. The [executable evaluator](ATL/Model/FiniteCheck.lean) is verified. The [cost analysis](docs/semantica/coste-evaluador.md) records the remaining end-to-end bound. |
| Coaliciones y deducción | [Leyes de un paso, contraejemplos y corrección](docs/semantica/leyes-de-coaliciones.md). Argumento de corrección por inducción sobre las derivaciones sin premisas, para los CGS finitos de AHK. [Las leyes de un paso](ATL/Game/Coalition.lean), la [necesidad de que las coaliciones sean disjuntas](ATL/Examples/Switch.lean), el [fallo del converso de la regularidad](ATL/Examples/MatchingBits.lean) y los [principios de punto fijo sobre estados alcanzables](ATL/Game/Reachability.lean) están verificados. [Derivable.sound](ATL/Deduction/Soundness.lean) prueba por inducción la validez de toda derivación sin premisas en los CGS finitos de la firma. [Derived.lean](ATL/Deduction/Derived.lean) contiene las derivaciones de los diez apartados de la proposición 28. El juego de los dos bits refuta también la derivabilidad de la conversa de la regularidad. |
| Completitud | [Consistency.lean](ATL/Deduction/Consistency.lean) define consistencia sintáctica y satisfacibilidad finita. Demuestra la reducción a existencia de modelos y el lema 31 para familias finitas, incluida la vacía. El modelo en árbol, el lema de verdad y la existencia de un modelo para toda fórmula consistente están demostrados. [FiniteModel.lean](ATL/Completeness/FiniteModel.lean) construye el testigo en `FiniteCGS`, demuestra la equivalencia entre validez finita y derivabilidad y proporciona un contramodelo finito para cada fórmula inderivable. |
| Forma normal y clausuras | Verificadas la proposición 30 y las definiciones 23–24. La clausura ordinaria es mínima y su lista tiene a lo sumo cuatro entradas por nodo sintáctico. La extendida agrupa las combinaciones positivas de cl⁺ por equivalencia tautológica de las fórmulas interpretadas. Lean prueba la existencia de una lista finita que cubre las clases mediante elección clásica. |
| Etiquetas locales | [LocalConditions](ATL/Completeness/LocalConditions.lean) especifica las dos cláusulas de la definición 32 por perfil de movimientos y verifica que las etiquetas dadas por la satisfacción las cumplen. `fulfilment` distingue la meta de U positivo y la guarda negada de G negativo (definición 21). |
| Árbol de un paso | [Lema 33](ATL/Completeness/LocalTree.lean). De una raíz sintácticamente consistente se obtienen etiquetas consistentes para cada perfil y se demuestran las dos obligaciones de X. Con `n` agentes y `k > 0` acciones por agente, las funciones `childIndex` y `profileOfIndex` identifican los hijos con `Fin (k ^ n)` en ambas direcciones. |
| Etiquetas maximales y lema 35 | [Γ y extensión de etiquetas](ATL/Completeness/MaximalLabels.lean). La consistencia se expresa en el cálculo de Hilbert y la maximalidad por inclusión dentro de la clausura extendida. [Fórmula característica](ATL/Completeness/Characteristic.lean). La conjunción de una etiqueta maximal la distingue de todas las demás. La disyunción de esas conjunciones para un subconjunto Y de Γ pertenece exactamente a las etiquetas de Y. Los casos vacío y universal están incluidos. |
| Realización de eventualidades | [Definición 34](ATL/Completeness/Realization.lean) sobre caminos completos hasta una hoja. [Lemas 36–37](ATL/Completeness/Eventualities.lean) para ambas eventualidades, con etiquetas en Γ. El teorema `component_exists` proporciona los componentes finitos de la definición 38 y el lema 39, cada uno con al menos un nivel de sucesores. |
| Árbol final y completitud | [Agenda y etiquetas](ATL/Completeness/FinalTree.lean), [realización desde cada dirección](ATL/Completeness/GlobalRealization.lean), [estrategias sobre historias de estados](ATL/Completeness/TreeModel.lean) y [verdad en toda la clausura extendida](ATL/Completeness/Truth.lean). `tree_model_exists` y `countermodel_of_not_derivable` se enuncian para la sintaxis original. |
| Lean | Compilación limpia con Lean 4.33.1, auditoría de axiomas y comprobación con `leanchecker` de los módulos del paquete y de los módulos de ejemplos. Comandos en el [README](README.md). |

## Historical research notes

El bloque de sintaxis y satisfacción queda cerrado. Frente a `ATLForm` y `models` de Path1 (revisión `38522f90`), usamos las seis producciones de AHK y definimos X, G y U por estrategias. Las constantes primitivas de Path1 son una ampliación de esa gramática. X recupera la lectura local de Path1 mediante un teorema.

El lema 33 admite una lista finita en forma normal. La cota cuenta sus entradas con X como operador principal. Una lista sin repeticiones da la cardinalidad del conjunto de la fuente. Si no hay exigencias de X, basta una acción por agente. La raíz conserva su etiqueta original. Internamente, una exigencia negativa de la coalición total aporta el objetivo dual en todos los hijos. Para las demás exigencias negativas hay un agente externo que puede ajustar la suma modular después de fijar la jugada de la coalición. La acción que codifica el residuo `r` es `m + r`, donde `m` es el número de peticiones positivas tras la normalización.

La extensión de una etiqueta normal consistente a Γ conserva cada entrada que pertenece a cl⁺ de la fórmula de referencia (`extend_normal_label`). El lema 35 produce una clase de la clausura extendida. La fórmula ATL concreta se obtiene con `ExtendedClosure.formula`. La prueba de `valuation_of_maximal` usa una asignación proposicional para leer la pertenencia a la etiqueta. El lema de verdad ya conecta esa pertenencia con la satisfacción estratégica en el modelo en árbol.

En los lemas 36–37, la fórmula característica designa las raíces que admiten un árbol donde se realiza efectivamente la eventualidad. En cada hijo seleccionado se puede por tanto obtener un árbol y una estrategia o coestrategia que ya la realizan. La proyección de un antecedente sobre Γ conserva su consistencia conjunta con toda la etiqueta maximal, incluso cuando contiene un X auxiliar externo a la clausura. [Proyección](ATL/Completeness/Projection.lean) · [Sucesores en Γ](ATL/Completeness/LabelledSuccessors.lean) · [Composición de testigos](ATL/Completeness/RealizationTrees.lean)

El número de acciones por agente es uno más que el número de fórmulas sintácticas distintas de cl⁺ con X en la cabeza, contando ambos signos. Todos los componentes del mismo problema usan esta cota. Una etiqueta en Γ contiene clases de la clausura extendida. Para consultar las exigencias temporales y sus operandos se usa `displays`, que comprueba la pertenencia de su clase a la etiqueta para un miembro de cl⁺. La negación normalizada de la guarda de G y los operandos de U que se necesitan en estas consultas pertenecen a la clausura.

La dirección de un nodo guarda los perfiles completos recorridos, con el más reciente primero. Al llegar a una hoja se identifica su etiqueta con la raíz del siguiente componente. El cambio de componente no consume una jugada adicional. El calendario puede repetir una eventualidad si hay entradas repetidas y la prueba de recurrencia cubre cada eventualidad presente. Con una agenda vacía se abre una capa ordinaria. Un perfil distinto lleva a un hijo distinto, lo que permite recuperar la historia de perfiles desde la historia de estados. Para una coestrategia se construye explícitamente un camino compatible frente a cada estrategia candidata de la coalición.

En el modelo finito del teorema 46 cada estado codifica la fase de la agenda y el subárbol que queda por recorrer. Al salir de una hoja, su etiqueta determina el componente siguiente. Una agenda vacía tiene periodo uno. La enumeración puede contener estados inalcanzables y repeticiones. [La transición conmuta con la proyección](ATL/Completeness/FiniteComponents.lean) y la valoración coincide en los estados relacionados. Si dos perfiles dan el mismo sucesor observado, la [prueba de transferencia](ATL/Model/Transfer.lean) escoge un perfil compatible con la estrategia para reconstruir una historia. La elección depende solo de los estados que ha observado la coalición. Así se preserva la verdad de cualquier fórmula ATL en cada nodo proyectado. La construcción usa elección clásica.

El [corolario 45](ATL/Completeness/Branching.lean) fija la aridad mediante la longitud sintáctica original. Cada nodo normalizado aporta hasta cuatro entradas de clausura y cada entrada hasta dos variantes de X por coalición. La acción de reserva da un menú uniforme de `K = 4 * L * (1 + 2 * 2^n) + 1`. Al ampliar un menú, se conservan todas las elecciones originales y cada elección añadida se proyecta en una original. La prueba conserva la verdad incluso si las estrategias dependen de la historia completa. Los perfiles ampliados distinguen exactamente los `K^n` hijos de cada nodo. Las valoraciones pueden variar aun para fórmulas de la misma longitud.

La [equivalencia posicional](ATL/Model/Positional.lean) demuestra la igualdad de los conjuntos de verdad para cualquier fórmula sobre estados `Fin q`. Para X se elige un movimiento ganador en cada estado del predecesor; para G, un movimiento que conserva el invariante ganador. Estas dos pruebas admiten estados arbitrarios. Para U fuerte se usa la estrategia por capas con plazo finito. La inducción sobre la fórmula aplica estas equivalencias también en los operandos anidados. El [juego de los dos bits](ATL/Examples/MatchingBits.lean) comprueba una X de la gran coalición que contiene una G de la coalición vacía.

La [bisimulación alternante](ATL/Model/Bisimulation.lean) usa las cláusulas de correspondencia para cada coalición en ambos sentidos, como en Laroussinie, Markey y Oreiby, FoSSaCS 2007, antes del teorema 10. Se comparan estados concretos, con tipos de estados y familias de acciones posiblemente distintos. El transporte del predecesor controlable prueba el caso X. La imagen de la región de seguridad es un invariante para G. En U, la inducción sobre la región ganadora exige que todos los estados relacionados satisfagan el objetivo temporal de destino. El teorema vale para juegos de cardinalidad arbitraria y estrategias de historia. [Ejemplo del interruptor con memoria y botón redundante](ATL/Examples/Switch.lean)

La [caracterización de Hennessy–Milner](ATL/Model/HennessyMilner.lean) demuestra el converso en juegos de imagen finita. Para cada jugada de una coalición se toma la lista de sucesores compatibles con ella. Por cada uno de esos sucesores, una conjunción finita excluye los sucesores del segundo juego con teoría de X distinta. La disyunción de estas conjunciones describe las clases que la coalición puede garantizar con la jugada. Aplicar X a esa disyunción proporciona la jugada correspondiente en el segundo juego. La demostración cubre asimismo la firma sin átomos: su gramática carece de fórmulas y la relación universal cumple las dos cláusulas de movimientos porque los juegos tienen acciones legales. La prueba adopta la semántica clásica de información perfecta y admite tipos de estados distintos. Como antecedente, Alur et al. estudian la caracterización lógica de la simulación para una coalición fija en ATS. [Alternating Refinement Relations, §4](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf)

La [comparación por rondas](ATL/Model/BisimulationDepth.lean) caracteriza la coincidencia lógica hasta cada profundidad de X en juegos de imagen finita. La ronda cero compara átomos. Sobre estados `Fin q` y `Fin r`, la relación en la ronda `q*r` es estable, constituye una bisimulación y coincide con la equivalencia para todo ATL. Cada par distinguible admite una fórmula orientada de profundidad a lo sumo `q*r`. En el [ejemplo de cuenta atrás](ATL/Examples/Countdown.lean), la primera profundidad que distingue los estados iniciales es exactamente la distancia al átomo. La prueba establece una cota suficiente y deja abierta su optimización.

La [semántica de CTL](ATL/CTL/Embedding.lean) usa caminos infinitos y un grafo de transición independiente de los operadores de ATL. La estrategia de la gran coalición que fuerza un camino dado puede elegir en función del número de estados ya visitados, por lo que admite visitas repetidas con sucesores diferentes. La igualdad de conjuntos de verdad cubre AX, EX, AG, EG, AU y EU, con anidamiento. En sentido inverso, un único jugador permite clasificar cada coalición según contenga o no al jugador, y así traducir toda ATL a CTL. Dos juegos de dos jugadores con el mismo grafo y valoración demuestran la separación para coaliciones propias. [Modelos y expresividad](ATL/CTL/Expressiveness.lean)

El [criterio de AHK](ATL/Model/FiniteTurnBased.lean) sobre los recuentos de acciones equivale a la definición de juego por turnos del paquete. La [dualidad de X](ATL/Game/TurnBased.lean) se demuestra localmente a partir de que la acción de un agente determina el sucesor. En juegos por turnos, las propiedades de punto fijo de U y G dan también la dualidad entre forzar alcanzabilidad y evitar el objetivo para siempre. En el [cruce ferroviario](ATL/Examples/Railway.lean) se verifica la tabla del ejemplo 2.2 de AHK y se demuestra que el controlador puede mantener pendiente una petición. En el [juego simultáneo de los bits](ATL/Examples/MatchingBits.lean) las dos imposibilidades estratégicas en el estado inicial descartan que haya un controlador individual.

El [objetivo de release](ATL/Game/Release.lean) exige la obligación en el instante de liberación y para siempre cuando nunca hay liberación. La región ganadora es el mayor punto fijo de `Y ↦ Q ∩ (P ∪ CPre(Y))` y admite un testigo posicional común en juegos concurrentes arbitrarios. En la clase por turnos se demuestra la dualidad de U fuerte con la coalición complementaria y se expresa release estratégico mediante una fórmula de ATL original. Los [dos bits](ATL/Examples/MatchingBits.lean) refutan esa dualidad generalizada a todos los CGS. Un [segundo ejemplo](ATL/Examples/Release.lean) refuta la distribución de la elección estratégica sobre las dos formas de satisfacer release en un camino.

La [familia de la figura 6](ATL/Expressiveness/ReleaseFamily.lean) usa un tipo de estados con un sumidero y cuatro constructores por nivel contando las dos variantes de la raíz. El índice Lean de valor cero representa el nivel positivo 1 del artículo. En `s₀` se totaliza el sumidero con un único perfil y un bucle. En cada nivel, `aᵢ` es absorbente y `bᵢ` conduce a la raíz ordinaria inferior. El cuarto movimiento en la raíz primada conduce, según la columna, a `bᵢ`, a la raíz primada o a `aᵢ`. Lean verifica el objetivo de release en cada raíz primada y su imposibilidad en cada raíz ordinaria, para toda altura. La prueba negativa usa una respuesta por fila; no exige una misma respuesta para todas las filas. También están probadas las caracterizaciones exactas del predecesor de cada jugador para cualquier conjunto objetivo en las raíces.

Los lemas 4.4–4.5 y la separación del teorema 4.3 están verificados en los prefijos finitos de la figura 6. Para una fórmula con m nodos, todas las raíces situadas en niveles de número al menos m coinciden en su valor de verdad. Lo mismo vale entre los estados b de esos niveles. La inducción cubre toda la gramática, con cualquier coalición en cada modalidad. Para G y U fuerte, la dependencia del nivel inferior se reduce a una función monótona de un único valor de verdad, que se estabiliza tras una aplicación. Dada cualquier candidata a definir el objetivo, basta elegir un par de raíces por encima de su tamaño. Ambas coinciden en la candidata y difieren en el objetivo. [Demostración Lean](ATL/Expressiveness/ReleaseAgreement.lean) · [Fuente primaria, §4.2.1](https://lmcs.episciences.org/826/pdf#page=22)

La [versión indexada](ATL/Expressiveness/FiniteRelease.lean) conserva la tabla de movimientos, la satisfacción de toda fórmula y el objetivo estratégico de la figura. En la numeración desde cero, el agente 0 es el jugador de filas y las proposiciones 0 y 1 representan a y b. Para cada candidata de tamaño m, `finite_separating_pair` exhibe dos estados del mismo `FiniteCGS 2 (4*m+1) 2` donde la candidata coincide y el objetivo difiere. Esto prueba la no definibilidad sobre toda la clase finita con esa firma. La cota indica el tamaño del testigo construido.

La revisión `38522f90` de Path1 ya incluía `InClosure` con reglas inductivas para signos y pasos temporales. En este repositorio se enumeran las subfórmulas de la gramática normal completa, se añaden los dos signos de cada continuación y se prueba minimalidad para las reglas de la definición 23. [Antecedente en Path1](https://github.com/david-arruga/ATL-LEAN/blob/38522f90a0b2c1115db61d56809e2e57ec133aeb/Lean/ATL.lean)

## Resuming work

Check the branch head and read the current checkpoint and the audit before resuming. Record the question settled, its evidence, the source revision, verification results and any remaining obligations. Earlier notes describe historical milestones.

[Alur, Henzinger y Kupferman (2002)](https://www.cis.upenn.edu/~alur/Jacm02.pdf) · [Goranko y van Drimmelen (2006)](https://doi.org/10.1016/j.tcs.2005.07.043) · [Laroussinie, Markey y Oreiby (2008)](https://lmcs.episciences.org/826)
