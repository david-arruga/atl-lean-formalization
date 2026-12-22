# Architecture notes from the literature review

These findings describe proof obligations for the [catalogue](THEOREM_CATALOGUE.md). The [roadmap](ROADMAP.md) orders the proofs. Check the catalogue for the status of each construction. The [December source audit](docs/audit-2026-12-13.md) records the current implementation.

[RelationReader](ATL/Encoding/RelationReader.lean) through [RelationLinear](ATL/Encoding/RelationLinear.lean) implement exact syntax recovery on three stacks and bound first halt by a decreasing potential.

[RelationBank](ATL/Encoding/RelationBank.lean) through [RelationPhysical](ATL/Encoding/RelationPhysical.lean) lower the syntax pass to fifteen work tapes and a read-only input tape.

[RelationFault](ATL/Encoding/RelationFault.lean) through [RelationValidationSpec](ATL/Encoding/RelationValidationSpec.lean) recognize both terminal controls and connect the parser to two explicit translations. [RelationConsumerSpec](ATL/Encoding/RelationConsumerSpec.lean) recovers the reference result from the three output tapes.

[RelationCircuit](ATL/Encoding/RelationCircuit.lean) compiles synchronous refinement to a postfix machine. [RelationVMDecision](ATL/Encoding/RelationVMDecision.lean) connects validation, functional code generation and execution. [RelationVMLinear](ATL/Encoding/RelationVMLinear.lean) charges the installed program.

[RelationLabelWriter](ATL/Encoding/RelationLabelWriter.lean) and [RelationAddressWriter](ATL/Encoding/RelationAddressWriter.lean) emit initialization cells and unary reads, restoring all supplied fields. [RelationAddress](ATL/Encoding/RelationAddress.lean) fixes the stride of rectangular matrices.

[RelationStreams](ATL/Encoding/RelationStreams.lean) projects the row scanner onto fifteen stacks. [RelationStreamClock](ATL/Encoding/RelationStreamClock.lean) prices a complete explicit game including header preparation.

[RelationDriver](ATL/Encoding/RelationDriver.lean) and [RelationParallel](ATL/Encoding/RelationParallel.lean) compose first stops. [RelationPrepareSpec](ATL/Encoding/RelationPrepareSpec.lean) combines validation with two disjoint physical field readers.

[RelationSeed](ATL/Encoding/RelationSeed.lean) traverses the two label matrices with [exact clocks](ATL/Encoding/RelationSeedSize.lean). [RelationInitialSpec](ATL/Encoding/RelationInitialSpec.lean) ties the physical prefix to both comparison programs.

[RelationNumeralList](ATL/Encoding/RelationNumeralList.lean) decodes identifier streams. [RelationNumbers](ATL/Encoding/RelationNumbers.lean) runs four disjoint decoders with the earlier output preserved.

[RelationFilter](ATL/Encoding/RelationFilter.lean) through [RelationGroupList](ATL/Encoding/RelationGroupList.lean) relate the canonical action and destination streams to the nested menus. [RelationGroupWitness](ATL/Encoding/RelationGroupWitness.lean) tests interleaving.

[RelationGather](ATL/Encoding/RelationGather.lean) through [RelationGatherTime](ATL/Encoding/RelationGatherTime.lean) implement exact stable grouping and row consumption on a fixed bank.

[RelationCut](ATL/Encoding/RelationCut.lean) through [RelationIndexed](ATL/Encoding/RelationIndexed.lean) route paired physical menu generation and prove separate time and output bounds.

[RelationScript](ATL/Encoding/RelationScript.lean) through [RelationFramedRead](ATL/Encoding/RelationFramedRead.lean) compile nested loops on fixed registers and emit matrix lookups inside live streams.

[RelationClose](ATL/Encoding/RelationClose.lean) through [RelationNestCost](ATL/Encoding/RelationNestCost.lean) implement both quantifier orientations as static loops with exact postfix output.

[RelationCell](ATL/Encoding/RelationCell.lean) through [RelationSweepCost](ATL/Encoding/RelationSweepCost.lean) generate an entire update stage with restored cursors.

[RelationRepeatCount](ATL/Encoding/RelationRepeatCount.lean) through [RelationPipelineLower](ATL/Encoding/RelationPipelineLower.lean) connect full binary decision and polynomial domination to the physical cap separation.

[RelationChoice](ATL/Encoding/RelationChoice.lean) through [RelationChoicePositiveTags](ATL/Encoding/RelationChoicePositiveTags.lean) connect the claim-game invariant, serial graph presentations, bijective vertex numbering, exact output sizes, a full bit stream, a seven-register prefix through all initial claims, positive-time destination addresses and the conditional log-space reduction for both comparison modes.

[PairRefinement](ATL/Model/PairRefinement.lean), [CoalitionRefinement](ATL/Model/CoalitionRefinement.lean) and [CoalitionRounds](ATL/Model/CoalitionRounds.lean) derive finite stopping and maximality from covering lists and connect the surviving pairs to indexed ATS matching.

[RelationProbe](ATL/Model/RelationProbe.lean) through [RelationVolume](ATL/Model/RelationVolume.lean) implement the matrix iteration and its counter. [RelationBoard](ATL/Encoding/RelationBoard.lean) checks listed proposals and [RelationPrice](ATL/Encoding/RelationPrice.lean) bounds the reply probes.

[SignatureCounting](ATL/Encoding/SignatureCounting.lean) through [SignaturePlayers](ATL/Encoding/SignaturePlayers.lean) test the two uncharged signature parameters independently and give matching examples. The lower bounds are independent of the schedules of the two translators.

[RelationWire](ATL/Encoding/RelationWire.lean) through [RelationLimited](ATL/Encoding/RelationLimited.lean) parse two pointed bodies, validate menus, tabulate replies and meter selected events. [RelationTheory](ATL/Encoding/RelationTheory.lean) derives extensional normalization invariance.

[OrdinaryMatching](ATL/Model/OrdinaryMatching.lean) and [SerialComparison](ATL/Encoding/SerialComparison.lean) implement the ordinary graph specialization. [RelationGrowth](ATL/Encoding/RelationGrowth.lean) and [RelationSeparation](ATL/Encoding/RelationSeparation.lean) test the player hypothesis.

[PositiveNext](ATL/Model/PositiveNext.lean) and [SignedInclusion](ATL/Model/SignedInclusion.lean) characterize inclusion with separate positive and dual families. [SignedMatrix](ATL/Model/SignedMatrix.lean) and [RelationSigned](ATL/Encoding/RelationSigned.lean) decide the two-mask specialization. [ComplementTest](ATL/Model/ComplementTest.lean) tests the literal dual operator.

[ComplementMatching](ATL/Model/ComplementMatching.lean) and [DeterminedSimulation](ATL/Model/DeterminedSimulation.lean) derive the reverse condition and the image-finite equivalence. [UniformDual](ATL/Model/UniformDual.lean) gives the uniform converse. [TargetDeterminacy](ATL/Model/TargetDeterminacy.lean) separates the target-only assumption.

## Representation and signature checks

[ListedScan](ATL/Encoding/ListedScan.lean) checks set intersections by scanning bounded state indices. [ListedRow](ATL/Encoding/ListedRow.lean) selects proposals and writes a canonical row, with [ListedCost](ATL/Encoding/ListedCost.lean) distinguishing valid and invalid input budgets. [ListedCompiler](ATL/Encoding/ListedCompiler.lean) assembles the binary input for the existing checker. [ListedBudget](ATL/Encoding/ListedBudget.lean) reuses the profile generation count. [ListedFields](ATL/Encoding/ListedFields.lean), [ListedWire](ATL/Encoding/ListedWire.lean) and [ListedBinary](ATL/Encoding/ListedBinary.lean) read the source and validate its query. [ListedLength](ATL/Encoding/ListedLength.lean) relates the lists to input bits. [ListedPrepare](ATL/Encoding/ListedPrepare.lean) caches menu widths. [ListedMeter](ATL/Encoding/ListedMeter.lean), [ListedWordBound](ATL/Encoding/ListedWordBound.lean) and [ListedExponential](ATL/Encoding/ListedExponential.lean) bound counted events. [ListedEndpoint](ATL/Encoding/ListedEndpoint.lean) connects the checker, and [ListedGrowth](ATL/Encoding/ListedGrowth.lean) separates profile expansion from semantic necessity. See [the cost boundary](docs/listed-ats.md#what-the-counts-exclude).

[ListedTrace](ATL/Encoding/ListedTrace.lean) and [ListedDirectories](ATL/Encoding/ListedDirectories.lean) count bits and completed directories. [ListedTokenPull](ATL/Encoding/ListedTokenPull.lean) reads only the required mask. [ListedSlotCount](ATL/Encoding/ListedSlotCount.lean) and [ListedPullBudget](ATL/Encoding/ListedPullBudget.lean) bound the [refined compiler](ATL/Encoding/ListedPullCompiler.lean) even on rejection. [ListedMaskWork](ATL/Encoding/ListedMaskWork.lean) compares the old length guard with this new reader.

[ListedLocalWork](ATL/Encoding/ListedLocalWork.lean) accounts for complete prefixes. [ListedStaging](ATL/Encoding/ListedStaging.lean) separates retained heads from constructed lists. [ListedLocalFrame](ATL/Encoding/ListedLocalFrame.lean) and [ListedLocalCompiler](ATL/Encoding/ListedLocalCompiler.lean) carry both counters through the compiler. [ListedIndexStaging](ATL/Encoding/ListedIndexStaging.lean) gives exact late-failure counts. [ListedStagingBalance](ATL/Encoding/ListedStagingBalance.lean) explains which imbalances imply a frame failure.

[ListedAccumulator](ATL/Encoding/ListedAccumulator.lean) and [ListedRangeCheck](ATL/Encoding/ListedRangeCheck.lean) implement [ListedArithmeticIndex](ATL/Encoding/ListedArithmeticIndex.lean) using the existing [index order](ATL/Complexity/IndexOrder.lean) proofs. [ListedIndexCells](ATL/Encoding/ListedIndexCells.lean) bounds the total widths processed. [ListedArithmeticPass](ATL/Encoding/ListedArithmeticPass.lean) and [ListedArithmeticBudget](ATL/Encoding/ListedArithmeticBudget.lean) add digit reservations. [ListedDigitRegister](ATL/Encoding/ListedDigitRegister.lean) and [ListedRegisterReader](ATL/Encoding/ListedRegisterReader.lean) independently check acceptance with explicit digit lists.

[ListedCarry](ATL/Encoding/ListedCarry.lean) and [ListedHeaderWidth](ATL/Encoding/ListedHeaderWidth.lean) derive minimal binary widths. [ListedHeaderScan](ATL/Encoding/ListedHeaderScan.lean) and [ListedHeaderBind](ATL/Encoding/ListedHeaderBind.lean) cover failed and successful reads. [ListedCachedFrame](ATL/Encoding/ListedCachedFrame.lean) shares index readers in [ListedCachedCompiler](ATL/Encoding/ListedCachedCompiler.lean). [ListedHeaderExact](ATL/Encoding/ListedHeaderExact.lean) and [ListedCachedBudget](ATL/Encoding/ListedCachedBudget.lean) give exact header charges and revised reservations.

[ListedArrayWriter](ATL/Encoding/ListedArrayWriter.lean) implements nested packing. [ListedDirectoryLayout](ATL/Encoding/ListedDirectoryLayout.lean) and [ListedDirectoryImage](ATL/Encoding/ListedDirectoryImage.lean) specify the extra flat array. [ListedAddressAdder](ATL/Encoding/ListedAddressAdder.lean) and [ListedDirectoryAccess](ATL/Encoding/ListedDirectoryAccess.lean) implement two-probe reads. [ListedDirectoryFrame](ATL/Encoding/ListedDirectoryFrame.lean) connects them to the compiler. [ListedDirectoryFailure](ATL/Encoding/ListedDirectoryFailure.lean), [ListedDirectoryBudget](ATL/Encoding/ListedDirectoryBudget.lean) and [ListedDirectoryEndpoint](ATL/Encoding/ListedDirectoryEndpoint.lean) separate partial writes, construction and an explicit request sequence.

[ListedRequestTrace](ATL/Encoding/ListedRequestTrace.lean), [ListedRequestWidths](ATL/Encoding/ListedRequestWidths.lean) and [ListedRequestRow](ATL/Encoding/ListedRequestRow.lean) log selection and count radix reads. [ListedRequestModes](ATL/Encoding/ListedRequestModes.lean) implements both schedules. [ListedRequestCount](ATL/Encoding/ListedRequestCount.lean) and [ListedRequestBill](ATL/Encoding/ListedRequestBill.lean) prove their counts and flat charges. [ListedRequestCompiler](ATL/Encoding/ListedRequestCompiler.lean) preserves the previous receipt. [ListedRequestBound](ATL/Encoding/ListedRequestBound.lean), [ListedRequestBudget](ATL/Encoding/ListedRequestBudget.lean) and [ListedRequestComparison](ATL/Encoding/ListedRequestComparison.lean) bound and compare the two schedules.

[ListedProfileSpine](ATL/Encoding/ListedProfileSpine.lean) and [ListedProfileBuild](ATL/Encoding/ListedProfileBuild.lean) represent joint actions and enumerate them in order. [ListedProfileWalk](ATL/Encoding/ListedProfileWalk.lean) and [ListedProfileEmit](ATL/Encoding/ListedProfileEmit.lean) compare two list traversals. ListedRequestRow uses the cursor. [ListedProfileAccounting](ATL/Encoding/ListedProfileAccounting.lean), [ListedProfileReceipt](ATL/Encoding/ListedProfileReceipt.lean) and [ListedProfileBudget](ATL/Encoding/ListedProfileBudget.lean) link the new costs to both directory modes. [ListedProfileWitness](ATL/Encoding/ListedProfileWitness.lean) isolates quadratic restarting with one profile.

The [shared menu cursor](docs/listed-ats.md#shared-menu-cursor) replaces the size vector in Schedule.runRow. [RadixExpand](ATL/Encoding/ListedRadixExpand.lean), [RadixCursor](ATL/Encoding/ListedRadixCursor.lean), [RadixFold](ATL/Encoding/ListedRadixFold.lean), [RadixBorrow](ATL/Encoding/ListedRadixBorrow.lean), [RadixRegister](ATL/Encoding/ListedRadixRegister.lean), [RadixCharge](ATL/Encoding/ListedRadixCharge.lean), [RadixBudget](ATL/Encoding/ListedRadixBudget.lean), [RadixForward](ATL/Encoding/ListedRadixForward.lean) cover construction, equivalence, binary accounting and the comparison with nested projections.

[ListedStateDigits](ATL/Encoding/ListedStateDigits.lean), [ListedStateProbe](ATL/Encoding/ListedStateProbe.lean) and [ListedStateScan](ATL/Encoding/ListedStateScan.lean) refine the resolver called by Path.evaluate. [ListedStateRows](ATL/Encoding/ListedStateRows.lean) and [ListedStateMass](ATL/Encoding/ListedStateMass.lean) aggregate work by inspections and by payload. [ListedStateBudget](ATL/Encoding/ListedStateBudget.lean) adds the smaller reservation to each schedule.

[ListedPickRegister](ATL/Encoding/ListedPickRegister.lean) and [ListedPickCharge](ATL/Encoding/ListedPickCharge.lean) supply the binary selector used by Path.walk. ListedRadixBorrow depends only on the earlier request widths layer so the selector can reuse the countdown proof. [ListedPickWalk](ATL/Encoding/ListedPickWalk.lean), [ListedPickMirror](ATL/Encoding/ListedPickMirror.lean) and [ListedPickSource](ATL/Encoding/ListedPickSource.lean) aggregate over profiles and states. [ListedPickBudget](ATL/Encoding/ListedPickBudget.lean) and [ListedPickWitness](ATL/Encoding/ListedPickWitness.lean) connect the reservation to the two schedules and prove exactness on a one-profile family.

[ListedProjectControl](ATL/Encoding/ListedProjectControl.lean) through [ListedProjectCost](ATL/Encoding/ListedProjectCost.lean) refine the action cursor on ten local tapes using the native listed menu fields. The [contract](docs/listed-ats.md#physical-projection) separates selection, exhaustion and restoring the directory.

[ListedProjectPipe](ATL/Encoding/ListedProjectPipe.lean) connects directory preparation, Layer and Batch on a single bank. The [physical first halt](ATL/Encoding/ListedProjectHalt.lean) leaves the directory intact and selected proposal fields stacked in reverse order.

[ListedProjectIntersection](ATL/Encoding/ListedProjectIntersection.lean) through [ListedProjectPhysical](ATL/Encoding/ListedProjectPhysical.lean) resolve a row of selected fields with a binary countdown and a three-valued counter for the number of successful codes.

[ListedProjectControlModel](ATL/Encoding/ListedProjectControlModel.lean) through [ListedProjectComparison](ATL/Encoding/ListedProjectComparison.lean) connect the projection and intersection machines from an ordinary pointed ATS input to the explicit game output and prove exponential time with global coverage.

[ListedProjectExpandControl](ATL/Encoding/ListedProjectExpandControl.lean) through [ListedProjectExpandComparison](ATL/Encoding/ListedProjectExpandComparison.lean) materialize the shared output using a second bank of thirty tapes. [Uniform](ATL/Encoding/ListedProjectExpandUniform.lean), [Active](ATL/Encoding/ListedProjectExpandActive.lean) and [Separation](ATL/Encoding/ListedProjectExpandSeparation.lean) compare input measures for the same run.

[ListedSetMenu](ATL/Encoding/ListedSetMenu.lean) and [ListedSetRows](ATL/Encoding/ListedSetRows.lean) normalize the typed source separately from the index-preserving compiler. [ListedSetBisimulation](ATL/Encoding/ListedSetBisimulation.lean) transfers truth. [ListedSetSize](ATL/Encoding/ListedSetSize.lean), [ListedSetOutput](ATL/Encoding/ListedSetOutput.lean) and [ListedSetEndpoint](ATL/Encoding/ListedSetEndpoint.lean) relate the two size conventions to binary compilation. [ListedSetRepetition](ATL/Encoding/ListedSetRepetition.lean) separates redundant lists from extensional sets.

[CoalitionSimulation](ATL/Model/CoalitionSimulation.lean) isolates one coalition and tracks formula polarity. [CoalitionFamily](ATL/Model/CoalitionFamily.lean) uses Boolean next formulas to characterize the two-way relation. [PositiveSimulation](ATL/Model/PositiveSimulation.lean) uses positive theory inclusion for its one-way counterpart. [IndexedATS](ATL/Model/IndexedATS.lean) relates complementary responses to CGS outcomes. [FixedCoalitionTest](ATL/Model/FixedCoalitionTest.lean) separates exchanging systems from exchanging players. [Arrival](ATL/Model/Arrival.lean) gives a covering relation, and [ArrivalSize](ATL/Model/ArrivalSize.lean) bounds the membership list.

The [model comparison](docs/model-representations.md) gives a CGS-to-ATS construction that covers every original state and distinguishes fixed-coalition matching from all-coalition invariance. The [fragment analysis](docs/fragment-reductions.md) isolates the X-only lower bound for flat inputs and gives separate candidate translations for one-letter CTL and full classical ATL. The [mechanization review](docs/mechanization-review.md) lists transfer assumptions and candidate machine foundations. The [finite diagnostics](docs/review-checks.md) supply reproducible small cases for these arguments.

[Forward ATS writers](docs/arrival-wire.md) share the same listed semantics. The expanded format repeats rows and supports the existing reverse compiler. The shared format stores a dictionary with a reference for each target state. The decoder recovers the expanded value. The direct implementation uses profile positions and a sequential scan to avoid a search for each hit. Keep the two binary lengths separate, especially when the player count varies.

[Slice writer](docs/arrival-wire.md#validated-slices) validates with GameCost before a second pass. Its rows retain the successor words and use a local profile cache. The action-bit writer changes the counters while preserving the output. Cache, Slices and ActionBits are successive implementations of the shared layout.

[Tagged scans](docs/arrival-wire.md#serialized-row-cache) use the growing counter from the reverse translation. Tape scans the framed profile bits sequentially and proves equality with the tagged selection. The separate Active modules concern expanded size.

[Prepared translation](docs/arrival-wire.md#prepared-translation) reuses a list of unary profiles in the successor cut and dictionary. Generate.write is the all-word interface. Generate.success ties it to global coverage, the pointed Boolean answer, length and the combined event sum. Generate.sharp concerns the schedule only.

[Head](docs/arrival-wire.md#restoring-scan) is a local stack implementation of the framed proposal scan. The transition function reads the current bit and unary emptiness flags. The result includes a reversed output stack and unary hit count.

[MenuControl](docs/arrival-wire.md#menu-execution) runs Head as an inner control. The caller supplies a prepared cache, unary menu stream, width and output after labels. MenuControl.report replaces the menu writer and returns the sum of simulation limits. MenuControl.ticks is the separate sum of first-completion times.

[Stack and Physical](docs/arrival-wire.md#binary-stacks-and-tapes) factor the menu transducer through a finite top-symbol rule. The physical realization uses the existing Motion offsets on fifteen separate tapes. Physical.Batch records setup and the sum of first halts. It does not change the decision machine.

[Layer](docs/arrival-wire.md#unary-profile-generation) operates on dense menu stacks. Local.Program factors out the tape simulation and each instance supplies finite phases. Intermediate layers have unary lengths on the right stack. The generator needs no external profile count.

[Ticket](docs/arrival-wire.md#binary-tag-construction) preserves the binary register between rows. Ticket.writeWord uses Slices.parse for the validated cuts, then calls the layer, framing and menu controls. Ticket.ticks excludes work by the functional caller.

[RowMachine](docs/arrival-wire.md#integrated-row-execution) realizes a complete dictionary row on twenty tapes. A single functional driver carries unused fuel, width, address and output from call to call. RowMachine.threshold identifies the exact acceptance threshold on valid inputs.

[Feed](docs/arrival-wire.md#continuous-directory-execution) adds ten tapes to RowMachine. Feed.execution and Feed.physical use the actual word suffix following the start identifier. Feed.write keeps validation, preparation of the two widths and initial address, and assembly external. Feed.success records the corresponding semantic result and first physical halt.

[Census](docs/arrival-wire.md#counting-and-restoring-rows) replaces input slicing with a restoring count on fifteen stacks. Its field loop uses the original width. The total is unary and includes both state sorts. The writer still uses a functional header reader.

[Prime](docs/arrival-wire.md#widths-and-addresses) connects two width calls, the restoring scan and address construction on fifteen tapes. The resulting stacks initialize the directory pass.

[Pilot and Preamble](docs/arrival-wire.md#reading-and-writing-the-prefix) read the signature, save and widen the pointed index and enumerate the original states at the dictionary width.

[Engine](docs/arrival-wire.md#the-complete-validated-run) gives the promised forward computation on thirty binary tapes with blank. It reuses the directory core for setup and returns the shared word at the original input position.

[Measure](docs/arrival-wire.md#model-size-and-time) reprices the identical forward tape execution in model units, separates signature costs and exhibits a cubic lower bound at fixed signature.

[Bare.comparison](docs/arrival-wire.md#model-and-word-interfaces) takes a standalone valid model on a conventional input tape. [Gate.complete](ATL/Encoding/ArrivalGateWord.lean) handles all complete-instance words on the same work tapes with the extra restoring validator. Both leave the first output bit under the head.

## Modal reduction

**Tight ATL satisfiability on finite CGSs is EXPTIME-complete.** [TightComplete.complete](ATL/Complexity/TightComplete.lean) proves SAT-017 for the binary language requiring exactly the named players. A positive carrier is required, so empty support rejects. The 70 core entries now comprise 65 proved claims and five definitions. [Proof](docs/machine-choice.md#tight-satisfiability) · [Coverage and remaining work](ROADMAP.md#core-checkpoint)

**General ATL satisfiability on finite CGSs is EXPTIME-complete.** [GeneralComplete.complete](ATL/Complexity/GeneralComplete.lean) proves SAT-018 for binary inputs that permit additional players. A single tape machine handles every source width, including zero. [Scope and proof](docs/machine-choice.md#general-satisfiability)

**Finite ATL validity is EXPTIME-complete for each fixed positive player count.** [ValidComplete.complete](ATL/Complexity/ValidComplete.lean) proves SAT-024 for finite CGSs on binary words. [TightHard.both](ATL/Complexity/TightHard.lean) proves EXPTIME-hardness for both tight and general satisfiability. [Scope and proof](docs/machine-choice.md#finite-validity)

**ATL satisfiability on finite CGSs is EXPTIME-complete for every fixed positive player count.** [FixedComplete.complete](ATL/Complexity/FixedComplete.lean) proves SAT-013 on binary words. The machine checks the player header and charges the rewind. The logarithmic-space reduction emits a full empty mask for every strategic operator. Atom counts may vary. [Scope and proof](docs/machine-choice.md#fixed-player-satisfiability)

**Supplied-signature ATL satisfiability is EXPTIME-complete on finite CGSs.** [SuppliedComplete.complete](ATL/Complexity/SuppliedComplete.lean) combines the deterministic upper bound with a logarithmic-space reduction from every EXPTIME language. The reduction uses one player. [SerialHardness.hard](ATL/Complexity/SerialHardness.lean) proves finite serial CTL hardness with Booleans, AX and AG. Both classifications use polynomial-time many-one reductions. SAT-011 and the CGS formulation of SAT-014 are proved. [Scope and proof](docs/machine-choice.md#complete-supplied-sat-reduction)

**SAT-018.** The proof uses the [finite serial CTL construction](docs/reduction-sources.md#finite-serial-ctl-satisfiability) for CGS hardness. It works for all four signature conventions and needs no extension of the ATL grammar. The comparison below explains the issue with a different source problem.

In the proof of the arbitrary-agent lower bound, [WLWW06 Lemma 4.10](https://www.cs.ox.ac.uk/people/michael.wooldridge/pubs/jlc2006.pdf#page=21) translates a modal box into ⟨⟨∅⟩⟩X and expresses global truth via ⟨⟨∅⟩⟩G. This requires care when moving from Kripke structures to the total games used here. Standard [modal K](BIBLIOGRAPHY.md#sep) permits worlds without successors. Every pointed game here has a next state by [moveOutcome_nonempty](ATL/Game/Basic.lean).

**Test the unguarded translation.** Take global premise ⊤ and conclusion ◇⊤. A one-world frame with empty relation refutes global consequence in unrestricted K. In every total game, the proposed translation of ◇⊤ is ¬⟨⟨∅⟩⟩X ¬⊤, which holds at every state. Consequently the translated search for a countermodel is unsatisfiable. This rules out the unrestricted-source to total-target equivalence with this literal translation. It concerns a change of conventions. The published complexity classification remains the target.

**Candidate repair for the finite case.** Reserve a fresh proposition r marking real worlds. Translate atoms and Boolean operations homomorphically and put

$$
T(\Box\chi) = \langle\!\langle\emptyset\rangle\!\rangle X(r \to T(\chi)), \qquad
T(\Diamond\chi) = \neg\langle\!\langle\emptyset\rangle\!\rangle X\neg(r \land T(\chi)).
$$

For a global premise φ and a local counterexample to ψ, ask for satisfaction of

$$
r \land \langle\!\langle\emptyset\rangle\!\rangle G(r \to T(\varphi)) \land \neg T(\psi).
$$

- **Forward.** Mark every source world. Add one unmarked absorbing state and send each dead end there. Keep all existing edges. The resulting serial graph has a one-player CGS realization by choosing successors. Structural induction at marked states preserves the modal clauses, including vacuous box truth.
- **Backward.** Restrict to marked worlds reachable from the root by a path entirely in marked worlds. Keep edges between these worlds, allowing dead ends. Every marked successor of a retained world is retained. The same induction applies. The outer empty-coalition G supplies φ at each retained world while the root violates ψ.
- **Still required for this alternative.** Prove the finite source hardness or a finite countermodel transfer for global K, prove the encoding and translation cost, and track complement polarity. Global consequence maps to unsatisfiability. A hardness proof for satisfiability can start from nonconsequence using closure of EXPTIME under complement.

The repository’s [CTL reduction](ATL/Satisfiability/CTLReduction.lean) assumes a finite serial source explicitly. Its full language can also name the grand coalition. Its proof covers a different interface from the direct reduction used for SAT-018. Fresh r changes the propositional signature, so this repair alone would not prove the single-variable claim.

## Agent support and renaming

**SAT-015–018.** [GS09 Thm. 2.24](https://arxiv.org/pdf/0803.2306#page=9) gives the game construction behind [WLWW06 Lemma 3.2](https://www.cs.ox.ac.uk/people/michael.wooldridge/pubs/jlc2006.pdf#page=9). For any strict extension of the named players, replace all unnamed players by one whose menu at each state is the product of their menus. The coalition proposals for every occurrence in the formula are unchanged up to renaming. Completing a proposal ranges over exactly the same successors, because the joint outsider tuple can be packed or unpacked. In the reverse direction, one outsider takes the bundled role and all others have singleton menus.

[BundlePlayers](ATL/Model/BundlePlayers.lean) proves equality of state-path outcomes and preservation of CPre. The [structural induction](ATL/Satisfiability/Support.lean) uses preservation of arbitrary path objectives directly. [General](ATL/Satisfiability/General.lean) implements the fresh-player translation for typed masks. Full alternating bisimulation on a common agent type demands more than this argument needs. The transformation of a witness game need not be run by the formula reduction. For supplied to tight satisfiability, name missing agents in a valid conjunct. Charge its size relative to the signature encoding. Distinguish an enumerated set from a binary count with exponentially many unnamed positions.

## Co-strategies and strategic duality

**FP-006–008, FP-012–015.** [GvD06 Defs. 11–12](BIBLIOGRAPHY.md#gvd06) select a compatible successor for each proposal. [GS09 Defs. 2.26–2.32](BIBLIOGRAPHY.md#gs09) select a complete profile extending it. The [comparison](docs/co-strategies.md) gives the projection, choice-based lift, joint play recursion and a two-bit test for merged transitions. The [state and profile interfaces](ATL/Game/CoStrategy.lean) both use state histories.

The [temporal duals](ATL/Game/CoStrategyDuality.lean) use [one-step responses](ATL/Game/Coalition.lean#L55), complement the existing fixed-point characterizations and transfer strategies through a response game on the original states. The [rank argument](docs/co-strategies.md#how-much-finiteness-is-needed) needs only finitely many distinct successors at each state. A single uniform bound over all starting states is unnecessary. The [tree construction](ATL/Completeness/TreeModel.lean#L59) can observe move history in addresses. General state histories may merge profiles.

## Representation of coalition power

[Effectivity](ATL/Model/Effectivity.lean) connects the five abstract laws to CPre. [PowerRepresentation](ATL/Model/PowerRepresentation.lean) uses the existing residue lemma in MoveTable to let an outsider select an admissible outcome. [CofinitePower](ATL/Model/CofinitePower.lean) separates playability from exact representation. [PlayableModel](ATL/Model/PlayableModel.lean) and [PlayableValidity](ATL/Model/PlayableValidity.lean) establish the validity comparison independently of the representation construction.

**REP-001–003, REP-007–008.** See [the full effectivity argument](docs/effectivity.md) for a representation construction, the cofinite counterexample and localization of the two temporal induction schemes. For a state s, put Y in Eₛ(A) exactly when CPre(A,Y) holds at s. The sets in Eₛ(∅) are precisely the supersets of the set of actual successors. That set is a least member, giving a principal filter. This follows directly from [cpre_empty_iff](ATL/Game/Basic.lean). A general abstract playable effectivity function on an infinite outcome set may lack such a member.

Use [GJT13 Props. 4–6 and Thm. 1](BIBLIOGRAPHY.md#gjt13) when reading the older representation claim in [GJ04 Thm. 5](BIBLIOGRAPHY.md#gj04). Exact representation requires true playability in general. Ordinary playability suffices on finite outcome domains. Equality of ATL validities is a distinct statement for which GJT13 Remark 2 suggests a soundness and completeness argument. The number of players alone cannot settle this distinction.

## Alternation-free AMC and strictness

**EXP-005–006.** [AHK02 Thm. 6.1](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=31) includes the strict comparison between original ATL and alternation-free alternating μ-calculus. The embedding uses ν for G and μ for U. For strictness, [the formal argument](docs/amc.md) uses the existing release separation as a direct witness using one greatest fixed point

$$
\nu Z.\bigl(Q \land (P \lor \langle\!\langle A\rangle\!\rangle X Z)\bigr).
$$

Choose the two label predicates of [FiniteWins](ATL/Expressiveness/FiniteRelease.lean). Its [unfolding and coinduction](ATL/Game/Release.lean#L75) characterize that greatest fixed point. [LMO08 Thm. 4.3](BIBLIOGRAPHY.md#lmo08) and the finite Lean witness then exclude every equivalent original formula. [AMCStrictness](ATL/Expressiveness/AMCStrictness.lean) gives a separating pair on a table of 4m+1 states for each proposed ATL definition of m nodes. The full ATL* comparison is outside this result.

## Recurrence and persistence

[EXP-007](docs/recurrence.md) uses a separate finite graph argument. [RecurrenceGraph](ATL/Expressiveness/RecurrenceGraph.lean) and [RecurrenceAgreement](ATL/Expressiveness/RecurrenceAgreement.lean) give exact temporal reductions at quiet states and a syntax-size threshold. [RecurrencePaths](ATL/Expressiveness/RecurrencePaths.lean) constructs the CTL separating pair. [RecurrenceTable](ATL/Expressiveness/RecurrenceTable.lean) carries paths and formulas between the graph and an indexed one-player game. [FiniteRecurrence](ATL/Expressiveness/FiniteRecurrence.lean) excludes original ATL definitions. [RecurrencePolarity](ATL/Expressiveness/RecurrencePolarity.lean) proves the opposite cases by path splicing.

## Independent choices and branching

[Branching](ATL/Satisfiability/Branching.lean) connects a formula on dense singleton masks to legal joint completions. [BranchingWitness](ATL/Satisfiability/BranchingWitness.lean) reuses the base-two instance of MoveTable to encode the complete label vector as a state. [BranchingRows](ATL/Satisfiability/BranchingRows.lean) counts explicit joint profiles across all states, allowing one profile at each non-root state. [BranchingEncoding](ATL/Satisfiability/BranchingEncoding.lean) gives exact lengths and acceptance through the four binary SAT interfaces.

## Encoding and execution

[Fields](ATL/Encoding/Fields.lean) has no dependency on game semantics. The formula parser uses a depth limit obtained from the word length. [SignatureWords](ATL/Encoding/SignatureWords.lean) proves two transfers to supplied SAT on all words, including malformed inputs. [Validity](ATL/Encoding/Validity.lean) handles total negation reductions for positive fixed signatures. These statements do not charge machine time.

**MC-004–013.** The original sequential search and all-state evaluation gaps are documented in the [source audit](docs/audit-2026-12-13.md#findings). The [indexed design](docs/model-checking-plan.md) charges setup and computes every truth region once. The [direct reduction](docs/machine-choice.md#polynomial-time-to-explicit-model-checking) produces a two-player game with a fixed eventuality. The [layered alternating graph](docs/reduction-sources.md#fixed-formula-model-checking) remains an alternative. The [direct writer](ATL/Complexity/ChallengeBlock.lean) proves MC-007.

**SAT-009–018, SAT-025, SAT-028–031.** See [the upper-bound comparison](docs/satisfiability-upper-bounds.md) for the automaton, the matching-call estimate and the complete supplied-signature time proof. The exponential upper-bound branch uses type elimination. [SATPrepare.compose](ATL/Complexity/SATPrepare.lean) rejects invalid words and passes a marked tape to the continuation. [SATMarks.loaded](ATL/Complexity/SATMarks.lean) recovers the reverse instruction sequence from these positions. [SATEnd](ATL/Complexity/SATEnd.lean) finds the end from a marked start while preserving both tracks. [SATReadback](ATL/Complexity/SATReadback.lean) uses marked slices and generated continuations to reproduce the closure in the original order. [SATClassify.compose](ATL/Complexity/SATClassify.lean) passes a tape with first-occurrence flags to the next machine. [SATRepresentatives](ATL/Complexity/SATRepresentatives.lean) proves that skipping repeated subtrees preserves closure order. [SATRetain](ATL/Complexity/SATRetain.lean) specifies stable selection across variants. [SATEntryTest](ATL/Complexity/SATEntryTest.lean) performs one equality test with the two addresses already pinned. [SATCompileRows](ATL/Complexity/SATCompileRows.lean) schedules these comparisons and stores four retention bits per constructor. [SATRowInterface.compose](ATL/Complexity/SATRowInterface.lean) adds the table construction clock to a continuation starting at −3. [SATEnumerate](ATL/Complexity/SATEnumerate.lean) cycles over a second track with one bit per retained descriptor. [SATMaskTypes](ATL/Complexity/SATMaskTypes.lean) relates these masks to the ordered subsets and the functional local filter to the elimination labels. [SATLocalFilter](ATL/Complexity/SATLocalFilter.lean) tests each candidate on the tape. [SATBuildTypes](ATL/Complexity/SATBuildTypes.lean) records one decision bit per subset and returns at −3. [SATBankRound](ATL/Complexity/SATBankRound.lean) processes a snapshot of the live vector and commits decisions simultaneously. [SATPruneMachine](ATL/Complexity/SATPruneMachine.lean) composes preparation, the conditional elimination loop and the final root test. [SATLiveChecks](ATL/Complexity/SATLiveChecks.lean) separates the strategic and witness obligations. [SATVoteTape](ATL/Complexity/SATVoteTape.lean) reads the closure, parent mask and old bits to compute the successor decision. [SATVoteCounter](ATL/Complexity/SATVoteCounter.lean) verifies register order and a conditional loop clock. [SATVoteBound](ATL/Complexity/SATVoteBound.lean) counts abstract search events. [SATChildView](ATL/Complexity/SATChildView.lean) exposes the old vector through blank scratch. [SATChildAny](ATL/Complexity/SATChildAny.lean) visits the children and rolls back temporary marks. [SATChildQueries](ATL/Complexity/SATChildQueries.lean) lets the visitor inspect both rows. The [scan clock](ATL/Complexity/SATChildClock.lean) assumes a bounded visitor. [SATPairRound](ATL/Complexity/SATPairRound.lean) reuses the sweep for outer pruning and commits its result. [SATPairDecision](ATL/Complexity/SATPairDecision.lean) runs from ordinary input bits, with both tracks available during row tests. [SATPairFragment](ATL/Complexity/SATPairFragment.lean) instantiates the controller when there are no next slots. [SATSlotSite](ATL/Complexity/SATSlotSite.lean) locates explicit and generated requests. [SATSlotMatch](ATL/Complexity/SATSlotMatch.lean) checks typed rows given two vote guards per active slot. [SATSlotScan](ATL/Complexity/SATSlotScan.lean) composes this visitor with the live scan. [SATSingleVote](ATL/Complexity/SATSingleVote.lean) supplies the strongest profile for one slot, leading to a [restricted binary decision](ATL/Complexity/SATSingleDecision.lean). [SATRankPrevious](ATL/Complexity/SATRankPrevious.lean) finds the preceding retained slot. [SATRankGuard](ATL/Complexity/SATRankGuard.lean) compares a fixed index, preserving both masks. [SATCommonPairs](ATL/Complexity/SATCommonPairs.lean) reduces a common-coalition next test to ordered pairs under explicit hypotheses. [SATCommonDecision](ATL/Complexity/SATCommonDecision.lean) compiles one controller per slot count when the closure contains no eventuality claims. [SATRegisterFind](ATL/Complexity/SATRegisterFind.lean) locates a supplied slot. [SATRegisterAll](ATL/Complexity/SATRegisterAll.lean) can release its index while [SATPlayerAll](ATL/Complexity/SATPlayerAll.lean) reuses the register to traverse the coalition. [SATRegisterTeams](ATL/Complexity/SATRegisterTeams.lean) combines the loops. [SATLastBit](ATL/Complexity/SATLastBit.lean) reads the same player at a reference slot. [SATCommonCheck](ATL/Complexity/SATCommonCheck.lean) recognizes the structural domain of the pair rule. [SATBoundedPairs](ATL/Complexity/SATBoundedPairs.lean) chooses a precompiled matrix by actual count up to a fixed ceiling. [SATMatrixTape](ATL/Complexity/SATMatrixTape.lean) keeps two independent indices across child scans. [SATMatrixNext](ATL/Complexity/SATMatrixNext.lean) enumerates all ordered pairs on tape. [SATUniformCommon](ATL/Complexity/SATUniformCommon.lean) integrates this uniform test into binary decision for the same structural domain without eventuality claims. [SATProfileBuild](ATL/Complexity/SATProfileBuild.lean) constructs unary player fields. [SATProfileLoop](ATL/Complexity/SATProfileLoop.lean) quantifies over digit vectors with a separate context track. [SATProfileSearch](ATL/Complexity/SATProfileSearch.lean) connects a restoring visitor to the general next condition using direct signed votes. [SATSizeNext](ATL/Complexity/SATSizeNext.lean) constructs and clears the loop arguments from a live row. [SATDigitQuery](ATL/Complexity/SATDigitQuery.lean) addresses a unary digit and [SATGuardMachine](ATL/Complexity/SATGuardMachine.lean) checks a signed obligation on the prepared owner mask. [SATAdapterBridge](ATL/Complexity/SATAdapterBridge.lean) embeds both layouts into the matrix alphabet. [SATAdapterNext](ATL/Complexity/SATAdapterNext.lean) restores the row after a full or interrupted profile scan. [SATAdapterDecision](ATL/Complexity/SATAdapterDecision.lean) connects this test to binary input when the closure contains no eventuality claim. [SATWitnessPass](ATL/Complexity/SATWitnessPass.lean) reduces the witness condition to synchronous Boolean updates. [SATWitnessBank](ATL/Complexity/SATWitnessBank.lean) scatters the previous layer across the live bank. [SATWitnessPort](ATL/Complexity/SATWitnessPort.lean) and [SATWitnessScan](ATL/Complexity/SATWitnessScan.lean) verify the two physical calls separately. [SATDirectionVisit](ATL/Complexity/SATDirectionVisit.lean) connects them through a signed marker. [SATDirectionSource](ATL/Complexity/SATDirectionSource.lean) locates the retained request by content. [SATDirectionCell](ATL/Complexity/SATDirectionCell.lean) computes the next bit from a temporal source and a prepared previous layer. [SATLayerClock](ATL/Complexity/SATLayerClock.lean) accounts for complete witness queries. [SATFullRow](ATL/Complexity/SATFullRow.lean) scans the temporal sources after the next test. [SATFullDecision](ATL/Complexity/SATFullDecision.lean) proves SAT-009 for the full binary language. This machine recomputes tables and charges each invocation. [SATMatching](ATL/Complexity/SATMatching.lean) gives a separate matching count for shared tables. The certificate-producing search is a separate correctness witness. For hardness, the [local computation construction](docs/machine-choice.md#exponential-time-to-finite-serial-satisfiability) targets the same serial fragment as the [alternative based on MMTV08 and M11](docs/reduction-sources.md#finite-serial-ctl-satisfiability). The latter needs the all-branch termination assumption from CKS81. The [four signature cases](docs/reduction-sources.md#one-translation-for-four-signature-conventions) use only the empty coalition apart from a valid support conjunct where needed. The growing atom vocabulary leaves SAT-022 separate. [SAT-027](docs/fragment-reductions.md#one-letter-for-the-hardness-reduction) gives a candidate preprocessing step to close this gap.

## Machine interfaces

[Machine](ATL/Complexity/Machine.lean) depends only on Lean core. [Decision](ATL/Complexity/Decision.lean) imports Machine alone. The alphabet and control size are finite parameters of the machine. The decision budget is uniform over all words of each length. These modules establish first-halt semantics and closure under complement. Neither module assumes an ATL algorithm can be executed in a given time bound.

Use the [verified formula words](docs/binary-formulas.md) for both directions of each SAT classification. The [pointed game format](docs/implementation-contracts.md#a-reproducible-encoding-proposal) is [verified in Lean](docs/binary-games.md). The [working choice](docs/machine-choice.md) shares a single tape simulation and cell lemma between the two reductions. The two writers have different resource constraints. [Local](ATL/Complexity/Local.lean) implements a tick on the integer tape. [CellClaim](ATL/Complexity/CellClaim.lean) abstracts the index type, initial cells and neighbours so a finite cycle can reuse the same claim induction. [FiniteTape](ATL/Complexity/FiniteTape.lean) proves that the circular neighbours preserve all cell values through the chosen deadline. [Clock](ATL/Complexity/Clock.lean) bounds the explicit width and the succinct address length. The SAT writer remains open.

[ClaimGame](ATL/Complexity/ClaimGame.lean) represents the owner’s action by a choice depending on proof of ownership. All other action types are singletons. The [numbered table](docs/claim-numbering.md) enumerates owner choices directly and assigns one action to the other player. Duplicate transitions for invalid proposals and at time zero retain their own indices. [ClaimTruth](ATL/Complexity/ClaimTruth.lean) uses the library’s original strategic semantics and the same one-atom query on every instance. [ClaimTable](ATL/Complexity/ClaimTable.lean) transfers truth by alternating bisimulation to the explicit game. The generic numbering theorem permits state-dependent action sets.

### Space-bounded output

[Transducer](ATL/Complexity/Transducer.lean) shares the symbol and motion types with the decision machine. Its work tape starts at position zero and extends to the right. The read-only input has two bounded endmarkers. Only a control, the two head positions and the work symbols belong to an internal configuration. [WorkSpace](ATL/Complexity/WorkSpace.lean) charges all visited positions. [ConfigurationBound](ATL/Complexity/ConfigurationBound.lean) bounds halting time by counting snapshots of the visited prefix. The writer itself has no access to the snapshot encoding, the trace of visited positions or the emitted prefix. [ClaimSpace](ATL/Complexity/ClaimSpace.lean) imports the generic model and the numbered game to state the writer condition used by the hardness proof.

### Sequential game output

[OwnerOrder](ATL/Complexity/OwnerOrder.lean) projects joint profiles without losing multiplicity. [ClaimStream](ATL/Complexity/ClaimStream.lean) separates bit consumers from index loops. [ClaimAccess](ATL/Complexity/ClaimAccess.lean) reduces the input dependency of a row to at most one requested position. [ClaimCounters](ATL/Complexity/ClaimCounters.lean) bounds the numeric limits of those loops. The transducer must implement the lookups, counter operations and output without retaining the stream.

[BinaryCounter](ATL/Complexity/BinaryCounter.lean) implements increment and zero test on an existing register. The relation `Transducer.Silent` composes bounded segments within one machine. [CounterControl](ATL/Complexity/CounterControl.lean) transfers live steps into a shared control, redirects exits and relates bounded segments to the space and output of a reachable run.

[LengthRegister](ATL/Complexity/LengthRegister.lean) uses that control to compute the input length on a blank tape. Its prefix invariant tracks the input cursor, binary value, work head, output and space. [LengthNavigation](ATL/Complexity/LengthNavigation.lean) redirects this halt to any continuation over the same alphabet and verifies a round trip to the next free cell. The measured width determines sufficient capacity for the [stream counters](ATL/Complexity/ClaimCounters.lean).

[ScratchBlock](ATL/Complexity/ScratchBlock.lean) installs a marker beyond the length delimiter and dispatches to a continuation. A block writer appends a fixed number of high zeros and returns to the scratch marker. The padding run composes these operations from blank tape.

[ScratchLoop](ATL/Complexity/ScratchLoop.lean) embeds that block writer in a finite control. Each iteration tags and restores a length digit. The combined run from blank tape reaches the width supplied by the numeric capacity theorem.

[Adjacent](ATL/Complexity/Adjacent.lean) reuses the same loop with an empty target and one zero per source digit. Each extension uses the preceding register as its width reference. Chaining a fixed number of extensions preserves logarithmic space.

[RegisterMove](ATL/Complexity/RegisterMove.lean) describes registers by their contents and width. A marker scan preserves every cell. Starting from the last allocated marker, the combined machine can visit the preceding marker and return within the original budget.

[RegisterAccess](ATL/Complexity/RegisterAccess.lean) wraps a two-exit routine in a leftward scan and a pair of rightward scans. Iterating this construction gives a fixed-distance call. The tape invariant ensures navigation still works after the operation changes digits.

[RegisterBranch](ATL/Complexity/RegisterBranch.lean) routes a Boolean exit to one of two finite continuations with shared result labels. Its conditional increment tests one slot and can update another without exceeding the caller's visited interval.

[RegisterLoop](ATL/Complexity/RegisterLoop.lean) redirects a false exit to the original start state. A decreasing natural rank establishes finite execution. The increment example counts calls until carry and preserves all other registers.

[Decrement](ATL/Complexity/Decrement.lean) reinterprets work bits on reads and writes. The tick correspondence transfers the increment execution to subtraction of one with the same control and head interval.

[Transfer](ATL/Complexity/Transfer.lean) moves one unit at a time between two distinct registers. The source value is the decreasing rank. The proof records destination wraps and derives exact addition when the sum fits.

[PreservingAdd](ATL/Complexity/PreservingAdd.lean) records each unit move in a zero workspace and reuses the counted transfer to restore the source. It gives exact copying into a zero destination.

[Multiply](ATL/Complexity/Multiply.lean) decrements the multiplier and adds the preserved multiplicand to the accumulator. The nested loops reuse the same temporary slot and return to the same marker.

[ClockBase](ATL/Complexity/ClockBase.lean) scans the input from right to left to load m+2. The generalized `CursorExec` interface allows a silent call to reposition the input head while retaining the work-space guarantee. Ordinary register calls still preserve the input position.

[ClockPower](ATL/Complexity/ClockPower.lean) chains the loader with one increment and a fixed sequence of multiplications. Its `Ready` invariant exposes the original length, the base and the current power for conversion to the game deadline.

[ClockRound](ATL/Complexity/ClockRound.lean) turns the budget into the exact horizon used by the game. The target slot is determined by the exponent. The `Holds` invariant preserves all cells outside the target digits relative to the power stage.

[InputLookup](ATL/Complexity/InputLookup.lean) consumes a numeric index. Its control has three halting labels, decoded as an optional input bit. A private two-label view reuses the chaining theorem for the observed exit. The transition function is independent of the expected answer.

[ProbeDispatch](ATL/Complexity/ProbeDispatch.lean) maps each halting lookup label directly to the entry of a silent continuation. An outer Boolean gate bypasses the scan when there is no request. The continuation supplies the final Boolean exit and its own tape guarantee.

[ClaimAddress](ATL/Complexity/ClaimAddress.lean) copies the preserved index only on time-zero claims. The time slot then supplies the zero workspace for copying. The continuation starts on the original tape in both branches.

[ClaimInit](ATL/Complexity/ClaimInit.lean) turns the deadline tape into the initial claim counters by a guarded countdown. Its `Ready` predicate packages both counters, clear scratch space, the exact game horizon and the original length. The first probe uses a fixed Boolean predicate on the optional symbol.

[ClaimAdvance](ATL/Complexity/ClaimAdvance.lean) changes one counter at a time and proves exactness through the first excluded value. At a known last address it composes an address increment, reset and time increment. Comparison against the bounds is a separate control operation.

[TimeBoundary](ATL/Complexity/TimeBoundary.lean) tests equality to the successor of a reference register by reversible modular arithmetic. The time specialization preserves the whole tape. The combined routine advances from the address boundary and returns the end-of-block flag.

[AddressBoundary](ATL/Complexity/AddressBoundary.lean) nests the reversible comparison four times with alternating clock and scratch registers. One pair step combines an increment, the address test and conditional rollover. The final flag signals the end of the last pair.

[PairTraversal](ATL/Complexity/PairTraversal.lean) iterates the pair step until its final flag. The proof records the tape at each call boundary and derives a trace of the actual loop. The machine retains only its current registers. The output loops below use one linear index to visit the pairs and emit the cell blocks.

[ClaimRows](ATL/Complexity/ClaimRows.lean) maps a pair entry and a cell code to a claim ID. The nested consumer agrees with the global order and shares the optional input bit across each cell block. Its dispatch theorem uses the actual entry tape. The row fold still operates on an unrestricted consumer.

[ChallengeRows](ATL/Complexity/ChallengeRows.lean) enumerates predecessor times, positions and triples. The three targets use circular neighbours and the stored triple. The complete abstract fold concatenates the initial states, claims and challenges in global order. It has no resource bound on its consumer.

[FixedOutput](ATL/Complexity/FixedOutput.lean) stores a fixed bit string in finite control. Linking it preserves the work tape and output prefix. The initialized machine emits the player and atom headers. A second application appends the fixed formula given a writer for all preceding fields.

[UnaryOutput](ATL/Complexity/UnaryOutput.lean) extends the silent countdown with an output instruction after each test and guarded decrement. Only the register distance enters the control. For the third header, a preceding stage must supply the state count in slot 3. Emission then restores the initialized tape and preserves peak space.

[StateCount](ATL/Complexity/StateCount.lean) supplies the count by reusing the time slot as a multiplier and the address slot as temporary storage. The clock stays intact. The proof links initialization, fixed output, silent arithmetic and unary output to give the first three headers from blank tape.

[RootIndex](ATL/Complexity/RootIndex.lean) reloads the count and decrements it. A five-state control scans the predecessor from the high end of slot 3, clearing digits as it emits the root field. The operation recovers the initialized configuration before row emission.

[RootRow](ATL/Complexity/RootRow.lean) links fixed output for the root label, a clock-based computation and unary emission of the owner move count, and fixed output for the inactive player. The resulting halt exposes the initialized bank to the successor writer.

[RootSuccessors](ATL/Complexity/RootSuccessors.lean) factors the root successor list into address, symbol and control loops. Each accepting control selects a final-time claim. Every other control contributes a separate Lose field. Its fold specifies the bits emitted by the uniform address loop.

[DigitScan](ATL/Complexity/DigitScan.lean) shares the five-state traversal between RootIndex and [PaddedIndex](ATL/Complexity/PaddedIndex.lean). The root rule emits a zero for every significant digit. The general rule suppresses the high one and copies the lower digits. Both clear the scanned register. The latter requires a marked value and a bank that can hold it.

[IndexMarker](ATL/Complexity/IndexMarker.lean) computes the leading one in slot 3. The common ceiling reserves room for any marked target when choosing the initial bank. The prefix machine halts with this one in place and the lower digits clear.

[RootTarget](ATL/Complexity/RootTarget.lean) and [RootChoice](ATL/Complexity/RootChoice.lean) implement a fixed move. [RootBatch](ATL/Complexity/RootBatch.lean) unrolls any prescribed number of legal address groups, preserving the original peak. The uniform construction below recomputes the high part of each marked index while the address remains live.

[OutputLoop](ATL/Complexity/OutputLoop.lean) extends the register proof interface to exact output segments. [LiveTarget](ATL/Complexity/LiveTarget.lean) separates inner calls at marker four from outer calls at marker five. The generalized StateCount.affine_at accepts an arbitrary bank size and home marker. The original affine_run retains its statement.

[RootLoop](ATL/Complexity/RootLoop.lean) walks the input-dependent address range with one fixed body. [RootComplete](ATL/Complexity/RootComplete.lean) proves freshness after the original initialization, extends the bank and gives a logarithmic prefix map. Clients can reuse the resulting Bank at address zero. The head is now at marker five. A routine written for marker four needs a neighbour call or an explicit return.

[SinkRows](ATL/Complexity/SinkRows.lean) uses fixed output for the five leading bits and a neighbour call for the padded self-loop index. Each sink preserves the extended bank, both heads and peak space. The suffix in before_claims exposes the remaining two state blocks and formula in order.

[FirstClaim](ATL/Complexity/FirstClaim.lean) reuses the sink index writer once per triple. The repeated fields are compiled into finite control because the source machine signature is fixed. The first claim is settled by the initial head position. The general case uses a seed comparison.

### Complete word and lower bound

[SecondClaim](ATL/Complexity/SecondClaim.lean) isolates the dependence on the first input bit and start control. [SeedBlock](ATL/Complexity/SeedBlock.lean) begins at the sink boundary and emits every initial row using one restored probe per address. [ClaimBlock](ATL/Complexity/ClaimBlock.lean) flattens the remaining pairs into a single counter. The same [bounded loop](ATL/Complexity/RootLoop.lean) supports the address and pair limits.

[PremiseWriter](ATL/Complexity/PremiseWriter.lean) prints the three references using reversible circular shifts. [ChallengeBlock](ATL/Complexity/ChallengeBlock.lean) supplies the exact final suffix, the first halt and a uniform bound on visited work cells. The [full proof](docs/transducers.md#complete-reduction) applies the semantic word reduction to obtain both P-hardness statements. It imposes no special answer at control zero. The machine and exponent are chosen once per source language.

### Evaluation on arbitrary words

[GameScan](ATL/Encoding/GameScan.lean) validates all fields before table construction. [GameCost](ATL/Encoding/GameCost.lean) counts successful and failed field attempts. [WordEval](ATL/Encoding/WordEval.lean) then executes reversed prefix instructions on a stack. The first implementation reuses the ordinary table reader. [FlatEval](ATL/Encoding/FlatEval.lean) instead retains the table suffix at each row and reads the requested successor by mixed-radix position. Equivalence of the two reports relies on the validation guard. The original model checker is unchanged.

[WordBounds](ATL/Encoding/WordBounds.lean) charges region sweeps and transition tests. [ProbeBudget](ATL/Encoding/ProbeBudget.lean) and [SweepSchedule](ATL/Encoding/SweepSchedule.lean) give additional bounds on forward distances and generated profile lists. The [cost summary](docs/word-evaluation.md) separates these quantities from machine ticks and the indexed worklist target.

### One-tape prefix execution

[TickPath](ATL/Complexity/TickPath.lean) records live segments of the existing decision machine. [DecisionLink](ATL/Complexity/DecisionLink.lean) routes exits without a reset or extra tick. [GameHeaders](ATL/Complexity/GameHeaders.lean) preserves the three sizes in unary. [TapeView](ATL/Complexity/TapeView.lean) and [TapeSweep](ATL/Complexity/TapeSweep.lean) establish the cost of individual moves and complete traversals on the integer tape.

[WidthCheck](ATL/Complexity/WidthCheck.lean) marks exactly the required field width. [CompareLoop](ATL/Complexity/CompareLoop.lean) reads those marks in reverse to decide the numeric bound. [RowHandoff](ATL/Complexity/RowHandoff.lean) combines first halt with a continuation theorem. [RowFields](ATL/Complexity/RowFields.lean) reuses the first two unary headers as counters. [TableHandoff](ATL/Complexity/TableHandoff.lean) reaches the first successor table and [DirectoryDecision](ATL/Complexity/DirectoryDecision.lean) transfers the remaining obligation to that position. The [machine contract](docs/decision-prefix.md) distinguishes prefix acceptance from a valid instance. The [decision record](docs/research-decisions.md) explains why the prefix uses repeated scans.

[MenuStream](ATL/Complexity/MenuStream.lean) checks a field before incrementing the profile counter. [TableCycle](ATL/Complexity/TableCycle.lean) charges both calls on the decision tape, assuming two boundary cells and a field implementation. [GuardedTable](ATL/Complexity/GuardedTable.lean) includes cleanup for one-bit indices on that layout. [MenuFrame](ATL/Complexity/MenuFrame.lean) and [FrameExit](ATL/Complexity/FrameExit.lean) now prepare and remove those cells.

[GapSimulation](ATL/Complexity/GapSimulation.lean) hides an interval while preserving the original index algorithm. [WideCycle](ATL/Complexity/WideCycle.lean) links the uniform field machine to the counter. [WidePrefix](ATL/Complexity/WidePrefix.lean) reaches the end of row zero for unbounded signatures. [SmallPrefix](ATL/Complexity/SmallPrefix.lean) reaches the query for at most two states. See the [time bounds and hypotheses](docs/row-machine.md).

[GameData](ATL/Complexity/GameData.lean) loops over all rows. [WordValidator](ATL/Complexity/WordValidator.lean) adds the pending-tree check and restores the initial tape on success. [ProgramMarks](ATL/Complexity/ProgramMarks.lean) marks the program for reverse traversal. The [machine contracts](docs/validation-machine.md) distinguish recognition of encodings from semantic evaluation.

[MarkedLoop](ATL/Complexity/MarkedLoop.lean) drives a returning instruction body. [StackDriver](ATL/Complexity/StackDriver.lean) connects this loop to the stack semantics. [BooleanCore](ATL/Complexity/BooleanCore.lean) supplies the two Boolean handlers and states the remaining uniform hypotheses. The [physical layout](docs/reverse-execution.md) separates the stack and program at −3. [AtomCopies](ATL/Complexity/AtomCopies.lean) supplies the value writes at known row positions.

[LabelLookup](ATL/Complexity/LabelLookup.lean) uses an in-place binary counter. [RowSample](ATL/Complexity/RowSample.lean) applies it inside any row. [RegionAnswer](ATL/Complexity/RegionAnswer.lean) applies the same control to a complete truth region. The [machine contracts](docs/atom-selection.md) distinguish the unconditional readout from the conditional traversal in [NavigationCriterion](ATL/Complexity/NavigationCriterion.lean).

[DualIndex](ATL/Complexity/DualIndex.lean) adds one persistent bit per symbol. [IndexedAtom](ATL/Complexity/IndexedAtom.lean) uses it to visit variable-length rows. [IndexedDecision](ATL/Complexity/IndexedDecision.lean) allows a tag handler to reject early. [BooleanDecision](ATL/Complexity/BooleanDecision.lean) instantiates a total language decider. The [strategic search](docs/row-index.md#two-counters-for-a-predecessor) reuses the menu odometer for each of two profile positions. [CounterCriterion](ATL/Complexity/CounterCriterion.lean) specifies the three remaining tape operations.

[GameQuery](ATL/Complexity/GameQuery.lean) implements a local predecessor call on a packed tape. [FrameQuery](ATL/Complexity/FrameQuery.lean) copies and clears the second menu. [RowQuery](ATL/Complexity/RowQuery.lean) installs and erases delimiter flags around the [nested physical search](ATL/Complexity/SearchMachine.lean). [HitSchedule](ATL/Complexity/HitSchedule.lean) gives each isolated field lookup. The [input boundaries](docs/predecessor-machine.md) explain the separate transfer, framing and iteration obligations.

[SuccessorStream](ATL/Complexity/SuccessorStream.lean) connects the isolated reads on an 864-work-symbol tape. [DistanceStream](ATL/Complexity/DistanceStream.lean) derives field width from the initial-state index. [StrideLoop](ATL/Complexity/StrideLoop.lean) builds temporary cuts. [GameStream](ATL/Complexity/GameStream.lean) performs the reads and appends the hits. [StreamTransfer](ATL/Complexity/StreamTransfer.lean) identifies the resulting data with the required frame. [QueryView](ATL/Complexity/QueryView.lean) connects the original menu and shifted answers to the local input through a reversible scratch encoding.

[StagedPredecessor](ATL/Complexity/StagedPredecessor.lean) composes the [word staging](ATL/Complexity/WordStage.lean), [instruction boundary scan](ATL/Complexity/PinEntry.lean), [mask shuttle](ATL/Complexity/MaskCopy.lean), [query simulation](ATL/Complexity/QueryTransport.lean) and [cleanup](ATL/Complexity/QueryCleanup.lean). [TrackProduct](ATL/Complexity/TrackProduct.lean) makes the persistent indexed stack and scratch components a single finite alphabet. The [staged contract](docs/staged-predecessor.md#remaining-obligations) is now internal to the restoring call.

[RestoringQuery](ATL/Complexity/RestoringQuery.lean) reads a top report and a single selected row. [DirectoryCall](ATL/Complexity/DirectoryCall.lean) derives the menu interval. [BoundaryCall](ATL/Complexity/BoundaryCall.lean) derives the header and table markers. [ReportLoop](ATL/Complexity/ReportLoop.lean) copies the top report into the negative workspace. [WorkReset](ATL/Complexity/WorkReset.lean) and [ReturnPins](ATL/Complexity/ReturnPins.lean) restore the complete input on either answer. [RowTraversal](ATL/Complexity/RowTraversal.lean) provides separate last, previous and exhaustion calls at the same operator address. See [the full local interface](docs/restoring-query.md).

[RegionNext](ATL/Complexity/RegionNext.lean) adds one finite component, fills it from right to left and commits after row zero. [NextDecision](ATL/Complexity/NextDecision.lean) uses the enlarged alphabet from raw input to first halt. It accepts exactly the true instances in the Boolean and X fragment. [FrozenFinish](ATL/Complexity/FrozenFinish.lean) uses another component for two immutable operands and unary iteration marks. [TargetSave](ATL/Complexity/TargetSave.lean) copies only the second frame. [GuardProjection](ATL/Complexity/GuardProjection.lean) moves the first frame onto its addresses. [UntilPrepare](ATL/Complexity/UntilPrepare.lean) seeds the aligned loop. [FullDecision](ATL/Complexity/FullDecision.lean) uses the enlarged alphabet for all six operations and proves first halt on every word. [ExplicitComplete](ATL/Complexity/ExplicitComplete.lean) identifies the upper and lower languages.

The separate [sparse algorithm](docs/sparse-regions.md) passes from [active menus](ATL/Complexity/ActiveMenus.lean) to [ordered numeric edges](ATL/Complexity/SparseEdges.lean). [WorklistMap](ATL/Complexity/WorklistMap.lean) transports final marks across renumbering. [SparseEval](ATL/Complexity/SparseEval.lean) materializes each occurrence and agrees statewise with RegionEval. [SparseWork](ATL/Complexity/SparseWork.lean) bounds specified events. Its counts exclude full representation and storage costs.

[DirectoryScan](ATL/Complexity/DirectoryScan.lean) compiles the table once. [SharedSchedule](ATL/Complexity/SharedSchedule.lean) orders the instructions and [WordEval](ATL/Complexity/WordEval.lean) connects the indexed implementation to satisfaction. [IndexKernel](ATL/Complexity/IndexKernel.lean) builds adjacency banks. [CounterKernel](ATL/Complexity/CounterKernel.lean) propagates along stored links and [WordFold](ATL/Complexity/WordFold.lean) reduces outgoing rows for X. [SharedCosts](ATL/Complexity/SharedCosts.lean) collects the [verified charges](docs/indexed-graph.md#what-is-charged).

[DenseSetup](ATL/Complexity/DenseSetup.lean) obtains the volume and reversed active directories directly. [EndpointWriter](ATL/Complexity/EndpointWriter.lean) supplies the graph programs using a bounded prefix stack. [RegionRoot](ATL/Complexity/RegionRoot.lean) takes indexed instructions and stores one fresh row per occurrence. [RegionCharge](ATL/Complexity/RegionCharge.lean) follows the actual schedule. See the [access assumptions and remaining costs](docs/direct-endpoints.md#what-the-bill-means).

[WordISA](ATL/Complexity/WordISA.lean) gives single-word transfers and register operations. [NextCode](ATL/Complexity/NextCode.lean) implements strategic X from the endpoint banks. [NextScheduler](ATL/Complexity/NextScheduler.lean) runs that branch as a subprogram while retaining the other macro operations. [NextDriver](ATL/Complexity/NextDriver.lean) connects dense preparation and the output copy. See the [primitive bounds and mixed driver](docs/strategic-next.md).

[DualPass](ATL/Complexity/DualPass.lean) isolates and reuses the X index code. [WorkCode](ATL/Complexity/WorkCode.lean) runs the counter algorithm with a separate port assignment. [TemporalCPU](ATL/Complexity/TemporalCPU.lean) combines the passes and the worklist with operand lookup and projection. [BooleanCode](ATL/Complexity/BooleanCode.lean) handles local operations. The [strategic scheduler](ATL/Complexity/StrategicScheduler.lean) plugs into [EvalPipeline](ATL/Complexity/EvalPipeline.lean). See the [combined bound and its assumptions](docs/strategic-worklist.md#accounting-and-composition).

[RowWriter](ATL/Complexity/RowWriter.lean) links guard, width, traversal and exit programs. [RowTrace](ATL/Complexity/RowTrace.lean) proves agreement with ordered emission, including arbitrary old frame contents. [IndexedPath](ATL/Complexity/IndexedPath.lean) plugs this schedule into the common evaluation pipeline. [RowTraffic](ATL/Complexity/RowTraffic.lean) counts transfers independently of final memory. See the [indexed writer](docs/indexed-writer.md) for the access assumptions and the remaining preparation work.

[MenuCode](ATL/Complexity/MenuCode.lean) issues a descending scan per state. [MenuPorts](ATL/Complexity/MenuPorts.lean) identifies two separate directory banks with the old array specification. [MenuComparison](ATL/Complexity/MenuComparison.lean) couples the two formula schedules after setup. [MenuCache](ATL/Complexity/MenuCache.lean) exposes the directory for reuse, and [MenuBatch](ATL/Complexity/MenuBatch.lean) sums the individual first-halt times. See [menu preparation](docs/menu-preparation.md) for variable signatures and the access model.

[TreeBuilder](ATL/Complexity/TreeBuilder.lean) emits constructors in preorder and copies each strategic mask once. [PrefixFetch](ATL/Complexity/PrefixFetch.lean) loads two scalar words in descending address order. [FetchControl](ATL/Complexity/FetchControl.lean) supplies a mask reference to the existing writer. [TreeAnswer](ATL/Complexity/TreeAnswer.lean) connects both dense and prepared calls to satisfaction. See [formula compilation and fetch](docs/formula-fetch.md) for precise clock assumptions.

[LabelSchedule](ATL/Complexity/LabelSchedule.lean) intercepts tag zero at fetch return. [LabelTree](ATL/Complexity/LabelTree.lean) runs with a supplied label bank. [LabelBoot](ATL/Complexity/LabelBoot.lean) first constructs that bank. The [clock comparison](docs/label-addressing.md) isolates the cost of addressing and the optional conversion. [TreeFrontier](ATL/Complexity/TreeFrontier.lean) and [TreeFrontierSharp](ATL/Complexity/TreeFrontierSharp.lean) bound the pending compiler references independently of the clock.

### Executable checks on the numbered game

Two sources of repeated work arose when exercising the smallest table. The previous [finite evaluator](ATL/Model/FiniteCheck.lean) returned a function per round. Lean 4.33.1 generated code that could construct the previous round again at each lookup. The private evaluator now returns a vector per subformula or round. The public check signature and correctness theorem are unchanged. Clients relying on unfolding the former recursive definition should use `check_correct`.

The [sequence reader](ATL/Encoding/Block.lean) now matches the numeric index directly to retrieve the head or recurse on the tail. Using `Fin.cases` here invoked induction during recursive lookup. The reader retains the same exact-prefix specification. Neither implementation change supplies the end-to-end running-time theorem.

The [theorem-level comparison](docs/machine-reductions.md) identifies a candidate shared circuit source. For MC-013 the address width must be logarithmic and the table must be streamed within logarithmic work space. For SAT-031 a verified polynomial-time compiler for the compact description would still need a separate formula writer. This alternative keeps the deterministic lower-bound route distinct from CKS81. Neither route changes the semantic core.

## Indexed model-checking theorem

[ActiveRows](ATL/Complexity/ActiveRows.lean) and [ActiveSchedule](ATL/Complexity/ActiveSchedule.lean) expose only indexed input ports. [ActiveReplay](ATL/Complexity/ActiveReplay.lean) transports the tick semantics to [ActiveMachine](ATL/Complexity/ActiveMachine.lean), whose last phase projects the entire truth region. [ActiveInput](ATL/Complexity/ActiveInput.lean) specifies live cells. [IndexedCost](ATL/Complexity/IndexedCost.lean) classifies both indexed and dense transitions. [IndexedTime](ATL/Complexity/IndexedTime.lean) links weighted first halts to [the semantic output contract](ATL/Complexity/ATLBound.lean). [AHK52](ATL/Complexity/AHK52.lean) gives the public results. See [the theorem guide](docs/ahk52.md) for the input representations, assumptions and limits.
