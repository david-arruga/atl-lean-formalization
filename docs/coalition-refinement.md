# Testing a specified coalition

[Catalogue](../THEOREM_CATALOGUE.md) · [Source comparison](model-representations.md#from-preservation-to-relation-testing) · [Verification](../PROGRESS.md)

## Deletion rounds

[AHKV98, pp. 7–9 and 16](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf#page=7) compares two designated states for one coalition. [Section 3, p. 6](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf#page=6) introduces the comparison with fixed sets of propositions and agents. The word languages here fix a player cap and encode the alphabet explicitly. Page 9 counts strict removals of state pairs. The semantic bound below does not require finite action sets or a bound on the number of agents.

[Refinement.round](../ATL/Model/CoalitionRefinement.lean) starts with equal labels. Retain an old pair when every required source move has a target move whose every reply has a related source reply. In the reverse direction swap the games and transpose the same relation. The required families may differ. The empty backward family gives simulation. Two identical families give bisimulation. In particular a singleton family never silently acquires its complement.

Every closed relation survives every round. A stationary round is itself closed. [PairRefinement.rectangle](../ATL/Model/PairRefinement.lean) applies finite-layer stabilization to removed pairs indexed by positions in a covering list. Duplicate indices cost positions but do not invalidate coverage. Thus q·r rounds suffice for q and r states, including empty carriers. [CoalitionRounds](../ATL/Model/CoalitionRounds.lean) specializes the result to indexed proposals with actual complementary responses and recovers positive theory inclusion and restricted classical ATL agreement. All coalitions recover alternating bisimulation. The formulas use the project grammar. This is a bound on rounds alone.

## Materialized relation tests

[RelationBoard](../ATL/Encoding/RelationBoard.lean) takes two pointed lists of rows on a common positive signature, a coalition mask and a direction flag. Each player's menu is nonempty. The caller supplies neither a resolver nor a formula. The atom in the internal adapter does not enter the test. On either invalid input the solver returns none. Otherwise the Boolean at the two designated states characterizes the existence of a label-preserving relation satisfying the indexed proposal clauses for the mask. In two-way mode both clauses use the same relation.

[RelationProfiles](../ATL/Model/RelationProfiles.lean) splits profiles into actual choices and complementary replies, padding unused coordinates with legal defaults. Merging forgets this padding. Every legal choice has a representative and every represented reply is possible. [RelationDecision](../ATL/Model/RelationDecision.lean) proves correspondence with the semantic rounds at every depth. One rectangular vector stores the previous answers.

The exhaustive instrumented scan visits even removed pairs. At depth n it charges exactly n·d·m·m′ reply lookups, where d is one or two and m and m′ count complete profiles over all states with multiplicities. At q·r rounds this is at most 2B^(2k+4) for k players if B bounds both state counts and both total menu lengths. This only counts relation reads inside the move quantifiers. Setup, label comparison, retaining old values, loop control, data access and physical time require separate accounting.

## Comparison words

[RelationWire](../ATL/Encoding/RelationWire.lean) encodes one positive player count, one positive atom count and two positive pointed bodies. Between the bodies is a mask with one bit per player. Each body gives the number of states, an initial index and the listed rows. The comparison mode is supplied separately. Exact prefix reading implies unique full decoding. Neither a proper prefix nor a proper extension is a valid word.

[RelationLanguage](../ATL/Encoding/RelationLanguage.lean) returns none exactly off the valid instances. On valid words the Boolean is true exactly when one relation satisfies the requested indexed clauses, including the designated pair. [RelationTheory](../ATL/Encoding/RelationTheory.lean) connects the one-way answer to positive theory inclusion and the two-way answer to agreement on the restricted classical grammar. In both cases the only strategic coalition is the mask. Extensional normalization preserves rejection and both Boolean answers by validity reflection and truth preservation.

**Meter.** [The capped evaluator](../ATL/Encoding/RelationLimited.lean) rejects a parsed player count above K before enumeration. For B bits it charges at most

- B+1 field attempts, including failure,
- twice A for both validation and preparation on two systems,
- 2 B^(2K+4) matrix lookups for replies.

Here P = 2B+1+B(3B+2)+1 and A = B(B+1)B^K + 2B·B^K·P + 2(B+1)B·B^K. Validation builds full profiles and inspects proposals. [Preparation](../ATL/Encoding/RelationPreparation.lean) builds the two side lists once per state and evaluates all merged replies, charging their inspections again. [Erasure](../ATL/Encoding/RelationEvents.lean) proves that computing both systems and the matrix even on invalid intersections leaves the verdict unchanged. Label tests, old-cell retention, address computation, bit traversal, arithmetic, allocation and machine instructions do not enter this metric. AHKV98 fixes the player set. These event theorems alone cannot certify PTIME membership or hardness.

## Ordinary matching and growth

[AHKV98, pp. 7–9](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf#page=7) uses the grand coalition to recover ordinary successor matching in the simulation hardness argument. [OrdinaryMatching](../ATL/Model/OrdinaryMatching.lean) proves that equivalence for arbitrary games. The empty coalition reverses the ordinary direction. Both results use the underlying edge relation from the CTL embedding.

[SerialGraph](../ATL/Encoding/SerialGraph.lean) takes a nonempty finite pointed labelled graph with a nonempty successor list at each vertex. Its one player chooses a singleton per outgoing edge. The intersection law holds and the induced edge relation is exactly list membership. [SerialComparison](../ATL/Encoding/SerialComparison.lean) preserves and reflects ordinary simulation or bisimulation at the designated pair using the all-player mask and a cap of one. Repeated edges are allowed. For the [typed adjacency encoding](../ATL/Encoding/SerialSize.lean) with shared atom count and E total edge occurrences, the pair word adds exactly 3+2E bits. No logspace reduction on arbitrary strings or external PTIME-hard source language is certified here.

**Why retain the cap?** Take two copies of [Growth.source](../ATL/Encoding/ListedGrowth.lean). One player permits only {0}, the other n players each offer {0} and {0,1}. All intersections equal {0} and each menu is already reduced. For every mask and either comparison mode the answer is true. The pair occupies 46n+37 bits. It forces exactly 4d·(2^(n+1))² reply lookups, with d equal to one or two. [RelationSeparation](../ATL/Encoding/RelationSeparation.lean) exceeds C times the input length to any natural power beyond any threshold. This concerns the uncapped exhaustive evaluator. The paper explicitly fixes the agent set on page 4 and its classification is unaffected.

## Positive next and dual operators

[AHKV98 p. 13](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf#page=13) defines dual strategies by universal quantification over strategies with an existential outcome. Read the A-fragment there with positive moves for A and dual moves for its complement. [Page 14](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf#page=14) uses inclusion in the simulation direction. This matters already for one next modality. We check that reading against the move test on page 7 without speculating about the intended statement.

[PositiveNext](../ATL/Model/PositiveNext.lean) admits literals, conjunction, disjunction, strategic next from F and dual next from B. A dual next of f is the negation of the same coalition's next of the negation of f. Syntactic dualization swaps the families. On image-finite systems, [SignedInclusion](../ATL/Model/SignedInclusion.lean) identifies inclusion with one relation that matches F forward and B backward. Finitely many possible successor states suffice even with infinite action sets. In one direction the finite test set construction uses disjunctions of conjunctions. In the other, truth transfer works on every classical formula supported at these polarities, including G and U. This yields the same inclusion for that larger language, without a claim about arbitrary path formulas.

**Test of the dual.** Reverse the [five-state pair](model-representations.md#which-coalitions-must-be-matched). The diagonal game simulates into the column-labelled game for the row player A. But the dual next of the complementary column player applied to ¬p holds only at the diagonal root. Every column there admits a false reply. A fixed column in the other game guarantees p. [ComplementTest](../ATL/Model/ComplementTest.lean) proves membership in positive normal form, truth and failure using the strategy semantics. Thus the literal dual reading already needs more than the fixed-A test in Theorem 6, independently of the two-way wording on page 16. The fragment without complementary dual operators retains its earlier characterization.

[SignedMatrix](../ATL/Model/SignedMatrix.lean) uses two independently supplied masks and one relation. Equal masks recover the old two-way matrix at every round. [RelationSigned.compare](../ATL/Encoding/RelationSigned.lean) takes the complement for the backward direction on the same pair words and rejects exactly the invalid cases. It decides inclusion for the indicated next fragment. The [reply count](../ATL/Encoding/RelationSignedReads.lean) is unchanged from the two-way test. The additional side tables require their own preparation.

## Source determinacy

**Sufficient condition.** Fix A. At each related source state assume that whenever A cannot force a set P in one step, its complement can force the states outside P. For any proposed complementary move at the target, call a source successor good when it is related to some possible outcome of that move. If A could force the bad states at the source, forward matching would supply an A move at the target. Complete it with the proposed complementary move. Its matched successor would be both good and bad. [ComplementMatching](../ATL/Model/ComplementMatching.lean) now uses source determinacy to force good states by one complementary move, before the next reply is seen.

Consequently [determined transfer](../ATL/Model/DeterminedSimulation.lean) needs no finite branching hypothesis in the preservation direction. For the image-finite converse, inclusion on positive next with the complementary dual is equivalent to fixed-A simulation when all source states satisfy the hypothesis. A turn-based source suffices. For valid finite boards the [mixed and one-way verdicts](../ATL/Encoding/RelationDetermined.lean) then coincide. This does not equate their costs.

**Which side?** [TargetDeterminacy](../ATL/Model/TargetDeterminacy.lean) lets only the column player choose at the target while retaining the diagonal source. The simulation and positive inclusion still hold. Complementary dual inclusion still fails. Thus control of the target alone does not remove the counterexample.

**Uniform converse.** For a fixed game G and coalition A, [DeterminacyConverse](../ATL/Model/DeterminacyConverse.lean) characterizes one-step determinacy at every state by reversal of all identity matchings into games on the same carrier. [UniformDual](../ATL/Model/UniformDual.lean) needs only one observable atom, varied over all valuations P and shared between source and target. Test just the complementary dual next of that atom, even restricting target edges to a subset of source edges. If A cannot force P at s, retain one completion of each A move at s outside P. At other states retain any legal completion. This defines a target on the same state and action types with forward identity matching. All target outcomes at s avoid P. Uniform preservation therefore entails that some complementary source move forces the complement of P. The response selection uses classical choice. This necessity is for uniform preservation over targets and valuations. A particular pair may agree accidentally.

These results isolate a sufficient hypothesis for the [AHKV98 pp. 13–14](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf#page=13) comparison within classical ATL. We do not attribute an additional turn assumption to the article. Its full path grammar, PTIME membership on a specified machine and hardness are separate obligations.

## Comparison reader

The input to [AHKV98, Theorems 3 and 8](../BIBLIOGRAPHY.md#ahkv98) consists of structures and a coalition. Defining total behavior on raw words is a repository refinement. [Reader.rule](../ATL/Encoding/RelationReader.lean) consumes the left signature and body, a mask of the common player width, then the right body. Unary counters use a zero test and unit updates. A fixed allowance K is available at entry. The first excess player bit rejects immediately. The three top-first output stacks hold the reversed left frame, reversed mask and reversed right body. The last stack omits the shared signature.

[The index loop](../ATL/Encoding/RelationIndex.lean) constructs the inclusive limit q−1 by binary increments and pads zero to one digit. It reverses that limit, consumes exactly one input bit per digit and restores the limit while comparing in reverse order. Thus the bit pattern 11 fails for q=3. Truncation does not supply implicit zeros. [The menu loop](../ATL/Encoding/RelationMenus.lean) requires at least one proposal but accepts zero members in a proposal. A row with an empty proposal can therefore reach the validation stage and fail there. The exact [recovery theorem](../ATL/Encoding/RelationRecovery.lean) includes the end-of-input check.

The [compositional bound](../ATL/Encoding/RelationHalt.lean) reserves a full input length at each nesting level, giving 4B⁵+8B⁴+8B³+12B²+34B+19. The [potential](../ATL/Encoding/RelationPotential.lean) replaces repeated reservations by a single 13B+1 credit account. Each consumed bit can finance at most twelve extra steps. In particular a state mark reserves five steps for row dispatch and seven for increment, reversal and cleanup. The count of binary ones pays for propagating carries. Each nonterminal tick decreases the account, even on an input that ends mid-field. [First halt](../ATL/Encoding/RelationLinear.lean) measures abstract stack instructions, with the input already on its stack. This argument makes no claim about the time to enumerate joint moves, check intersections or refine a relation.

## Physical comparison reader

[The stack bank](../ATL/Encoding/RelationBank.lean) has fifteen binary stacks. Instructions see only the control and fifteen top symbols. The proof of [step simulation](../ATL/Encoding/RelationStep.lean) handles two operations that would otherwise hide cost. Overwriting a low zero in a carry requires a pop and then a push. An unused allowance may remain on its own stack. No instruction clears arbitrary data when the parser finishes or rejects.

[The tape implementation](../ATL/Encoding/RelationTapes.lean) spends two simultaneous ticks per stack operation, with a second two-tick slot for the optional patch. [Initialization](../ATL/Encoding/RelationLoader.lean) writes the unary allowance on a blank work tape in 2K+1 ticks using a finite countdown for fixed K. Seeking and copying a B-bit input in reverse order takes 3B+2 ticks on a separate read-only input tape. Hence the first terminal configuration occurs by 2K+3B+3+4(13B+1). The [terminal theorem](../ATL/Encoding/RelationPhysical.lean) specifies rejection and all three successful output tapes, including head positions and blank cells. The cap bounds enumeration only in the later phases. The reader itself does not construct profiles.

## Validation of both systems

The [original translator](listed-ats.md#reverse-model-machine) assumes valid models. Its internal fault control is absorbing at stack level, but its original physical halt test only recognizes success. [Fault propagation](../ATL/Encoding/RelationFault.lean) covers a bad row after any valid prefix. The [checked controller](../ATL/Encoding/RelationChecked.lean) intercepts that fault before the next fetch. Neither the old valid-case proof nor the syntax check implies this result.

The [adapter](../ATL/Encoding/RelationSplit.lean) reverses both bodies, removes two terminated unary headers from the left and restores them on both inputs. It leaves the mask unchanged. The [pipeline](../ATL/Encoding/RelationPipeline.lean) uses fixed tape connections and separate initially blank work areas. It retires unused tapes, including partial output from a failed translation. It stops on the first failure. The [terminal theorem](../ATL/Encoding/RelationValidationSpec.lean) gives first halt by 2K+61B+17+768B^(K+3) simultaneous ticks from the raw input. For each of the two systems the proof uses the bound B^K on joint profiles per row. Positive menu lengths are charged even for empty proposals. No assumption of singleton intersections or duplicate-free sets is needed for the time bound.

A pass yields precisely two explicit pointed models and the input mask. [Consumer.interface](../ATL/Encoding/RelationConsumerSpec.lean) recovers the simulation or bisimulation answer from those three tapes alone. The observer reads the tapes as words, decodes the explicit games, checks signature agreement and computes the matrix. Its running time lies outside the bound. A negative comparison is a pass, whereas the no-answer case includes bad syntax, excess arity and failed intersections.

## Synchronous matrix execution

[AHKV98](../BIBLIOGRAPHY.md) Theorems 3 and 8 concern fixed-agent simulation and bisimulation. The [comparison word](#comparison-words) fixes the coalition by a common mask. Both modes use the same old relation. Only the second checks the reverse direction, transposing each lookup. This is different from substituting a complementary coalition. The [circuit](../ATL/Encoding/RelationCircuit.lean) encodes the four quantifiers in order. Every source proposal has a matching target proposal, every outcome of which has a related source outcome. The initial matrix compares labels. Each update conjoins the tests with the old bit, even for pairs that previously failed.

The [interpreter](../ATL/Encoding/RelationVM.lean) reads a postfix stream on a fixed bank of binary stacks. Unary lookup moves the prefix of the old matrix to a temporary stack and restores it before fetching the next instruction. A [barrier](../ATL/Encoding/RelationBarrier.lean) discards the old matrix only after all cells have been emitted. Starting at the label matrix, q·r synchronous sweeps suffice for systems with q and r states. The [execution proof](../ATL/Encoding/RelationExecution.lean) also recovers the final matrix and an exact first halt, including the read of the two designated states.

Let B be the raw input length and K the player cap. In each row the product of the two positive side-profile counts is bounded by B^K. With D = B+B^K, [sizes](../ATL/Encoding/RelationVMSource.lean) bounds program length L and stack steps by the explicit polynomial [budget D](../ATL/Encoding/RelationVMTime.lean). A second [amortization](../ATL/Encoding/RelationVMLinear.lean) bounds simultaneous tape ticks between 2L and 4L. The unused allowance per store pays for the two matrix traversals at the barrier. This is a bound from an installed generated program. It says nothing about malformed programs.

On arbitrary input the [functional compiler](../ATL/Encoding/RelationVMCompile.lean) sees only the validated explicit games and mask. It has no access to the answer or the original ATSs. [decides](../ATL/Encoding/RelationVMDecision.lean) characterizes a returned bit by exact encoding, the cap, legality and the semantic result. In particular a legal negative answer is distinct from rejection. The [endpoint](../ATL/Encoding/RelationVMEndpoint.lean) proves bounds on the two physical runs on either side of compilation. Bounding program length alone leaves the time to generate and install that program open. The [full pipeline](#physical-decision-and-cap-separation) below charges both operations. The [claim-game construction](#claim-games-for-both-comparisons) addresses the separate hardness question.

## Restoring instruction writers

Both [local writers](../checks/RelationWriters.lean) append to a reversed output stack with arbitrary existing contents. Each stack step takes two simultaneous tape ticks. They restore their input counters and leave their scratch stacks empty.

* [LabelWriter.physical](../ATL/Encoding/RelationLabelWriter.lean) starts at two aligned p-bit labels with arbitrary suffixes and a terminated unary width. It emits the bits of the initialization expression followed by the cell store. Each paired read writes the 24-bit equality circuit. Unwinding the saved digits restores both cursors while appending the conjunctions in postfix order. The first halt occurs after 2(30p+9) ticks, including the empty conjunction for p = 0.
* [rowMajor](../ATL/Encoding/RelationAddress.lean) identifies the first list index of (i,j) with ir+j for zero-based indices and r columns. [AddressWriter.physical](../ATL/Encoding/RelationAddressWriter.lean) reads three terminated unary counters i,j,r and emits the same unary read instruction as the compiler. Repeated passes over the width replace multiplication. It first halts after 2((2r+4)i+2j+5) ticks. It does not convert binary state identifiers into these counters.

The [initial traversal](#initial-matrix-from-raw-input) supplies fields to the label writer for every pair in row-major order. Neither a restored cursor nor an exact local clock accounts for finding a label in a variable-length game word. The writer must also append the barrier, generate the repeated tests, reverse the accumulated stream and install it.

## Separating explicit rows

The [original Feed controller](../ATL/Encoding/ArrivalFeedControl.lean) reads an explicit row before invoking a dictionary translator. [Streams.project](../ATL/Encoding/RelationStreams.lean) simulates just the part up to the destination count. With the internal row counter empty, control can never return to an active row after the translation starts. The outer loop owns the actual state count. This permits dropping the dictionary work tapes entirely.

For a row with k players, p label bits and n encoded bits, [rowBound](../ATL/Encoding/RelationStreamRow.lean) charges at most (11k+6)n+8 local steps. A positive menu size multiplies the current destination count by repeated unary copies. Each intermediate product is bounded by the final number of destination bits. The cursor consumes exactly the product of menu sizes times the identifier width. It restores the width, atom count and player count and leaves the next row or arbitrary suffix untouched.

[Streams.terminal](../ATL/Encoding/RelationStreamClock.lean) starts at a forward query-free game, runs the existing header pilot and first stops within 2(13N²+22N+15) simultaneous tape ticks for N model bits. It preserves the suffix and the starting identifier and separates the three reversed streams in state order. Its promise is a valid explicit game. The validation output has the opposite orientation. Reversing it and preparing forward fields remain separate costs.

## Parallel field preparation

The [unpacker](../ATL/Encoding/RelationUnpack.lean) starts with the actual reversed output of one validation call. It reverses the game, runs the row scanner, then reverses the labels, menus, destinations and designated state separately. The [growth lemma](../ATL/Encoding/RelationUnpackBound.lean) charges at most one new output bit per local step of the reverse translator. Its output length therefore fits the validation allowance W = 384 B^(K+3) for a B-bit word and player cap K. No assumed access to the completed length is needed at run time.

[Prepare.terminal](../ATL/Encoding/RelationPrepareSpec.lean) includes arbitrary raw words. On a pass the two fresh work banks receive the translated tapes simultaneously. The [slower bank](../ATL/Encoding/RelationParallel.lean) determines the first halt because the faster one stays fixed. The total price is at most the [validation allowance](#validation-of-both-systems) plus one handoff tick and 2(13W²+24W+21) simultaneous ticks. A rejected word needs just the handoff after validation. The [terminal data](../ATL/Encoding/RelationUnpackFields.lean) include four forward fields, unary counts and widths, and the unchanged reversed mask. Both successful answers and negative comparisons reach this branch. The label program, test sweeps and installation are still outside this clock.

## Initial matrix from raw input

The [initial writer](../ATL/Encoding/RelationSeed.lean) receives two dense label fields, unary counts of states q and r, an unterminated unary width p and any earlier output stack. It creates a terminated counter and calls the restoring equality writer once per pair. The [column pass](../ATL/Encoding/RelationSeedColumns.lean) keeps the left field stationary. Each [row](../ATL/Encoding/RelationSeedRows.lean) rewinds the full right field. After restoring the left field, the machine emits one barrier. [Seed.physical](../ATL/Encoding/RelationSeedClock.lean) gives first halt with both fields restored and the reversed stage above the old output.

[Exact sizes](../ATL/Encoding/RelationSeedSize.lean) are L = qr(28p+7)+4 bits and T = qr(33p+14)+q(3p+7)+p+9 stack steps. For positive q,r,p the local clock 2T lies between 2L and 4L simultaneous ticks. The exact identities also cover empty dimensions. The ratio bound needs hypotheses. For example q=r=1 and p=0 give 11 bits and 30 steps.

[Initial.terminal](../ATL/Encoding/RelationInitialSpec.lean) combines the preceding [parallel preparation](#parallel-field-preparation) with one wiring tick and at most 2T(B,B,B) further ticks, B the input bit length. The [wiring](../ATL/Encoding/RelationSeedWire.lean) uses existing tapes and blank work tapes. It preserves the menus, destinations, widths, player counts, designated points and original reversed mask. For each admitted pair the emitted bits form the exact shared prefix of the two comparison programs. This first barrier is a program instruction. The raw machine has yet to construct the suffix or execute that program.

## Unary state fields

[Numeral](../ATL/Encoding/RelationNumeral.lean) consumes equal-width state fields most significant bit first. For each bit b the controller replaces a unary prefix value n by 2n+b in 4n+3 local steps. A telescoping estimate bounds all digit updates by four times the final value plus three times the width. [Numeral.bound](../ATL/Encoding/RelationNumeralList.lean) includes field separators, width restoration, output reversal and the final empty-input check. For m identifiers below q, width d, the total is at most m(6q+4d+1)+2 local steps. The converter assumes the complete validated stream. It does not recognize malformed codes on its own.

[Order](../ATL/Encoding/RelationNumeralGame.lean) comes from tableBlock_order, with the last player varying fastest. The number of destination fields is at most the length of the explicit word because the width is positive, even on a singleton carrier. [Numbers.first](../ATL/Encoding/RelationNumbers.lean) starts at the raw comparison input. The two point and two destination banks use distinct tapes and the two width copies prepared on each side. The added price is at most one tick plus 2(W(10W+1)+2), W the earlier bound on explicit length. Menus, the reversed mask and the reversed program prefix remain parked. No sorting into coalition proposals has been charged yet.

## Stable coalition grouping

Full profiles use player order, with the last player varying fastest. Take one representative per coalition choice by keeping profiles with zero on every outside coordinate. For each representative keep all profiles agreeing with it at every inside coordinate. [Group.exactMenu](../ATL/Encoding/RelationGrouping.lean) proves equality of the resulting nested lists with the semantic preparation. This preserves order, repeated destinations and the empty and grand coalition conventions. [Group.result](../ATL/Encoding/RelationGroupList.lean) works on ordinary lists of action indices and destinations. Their serialized projections are exactly the existing Layer action stream and the output of the unary converter.

Consider three players with two actions each, transition 4a+2b+c and coalition consisting of the first and third players. The correct groups are [0,2], [1,3], [4,6], [5,7]. Consecutive pairs have the same lengths but would let the coalition force a number below two. [Witness.no_move](../ATL/Encoding/RelationGroupWitness.lean) rules out any such coalition move in the game. This tests the grouping algorithm, not a claim that the source paper uses consecutive pairs.

## Physical grouping of a row

The [controller](../ATL/Encoding/RelationGather.lean) starts with two identical framed profile streams, a forward coalition mask, a unary destination per profile followed by an arbitrary suffix and an output accumulator. Every vector must have the mask width. [Gather.walk](../ATL/Encoding/RelationGatherOuter.lean) scans the first copy for representatives. For each representative the inner loop compares unary coordinates, retaining equality only on the coalition, and consumes even the rejected destination fields. It rewinds the second stream and all visited destinations. [Gather.drain](../ATL/Encoding/RelationGatherDrain.lean) then uses the length headers to remove the auxiliary stream and exactly the corresponding destination prefix.

Each row contains true-tagged groups, each group contains true-tagged unary destinations, and false terminates each list. The result is pushed in reverse above the old output, preserving repetitions. [Gather.physical](../ATL/Encoding/RelationGatherTime.lean) gives exact first halt. With W bits in **one** profile stream plus the consumed unary destinations the upper bound is 2(5W+3)(W+1) physical ticks. This counts both scans, mask restoration and all rewinds. Generating and copying the profiles are separate operations.

## Physical menus from comparison words

[Rows.row](../ATL/Encoding/RelationGroupRow.lean) cuts one dense menu per mask bit and restores the mask. The reversed fields feed Layer.next directly. [Copies](../ATL/Encoding/RelationCopies.lean) pays two passes to supply the two input streams. The driver switches using the current menu cell and finite control. Positive player count ensures that a remaining row has a nonempty menu. The result concatenates the framed rows in state order and pushes them on the output stack. [Rows.table_eq](../ATL/Encoding/RelationGroupGame.lean) identifies the exact menus of the semantic table, with all destinations retained.

For an explicit game with at most N bits, a row of S bits has framed volume at most (3N+1)S. Charge a cubic factor in N times S+1 to that row. The sum of S+1 over all rows is at most N including the unary state count. This gives the quartic [Rows.budget](../ATL/Encoding/RelationGroupClock.lean). Independently [Rows.space](../ATL/Encoding/RelationGroupSpace.lean) bounds the serialized groups by (N+3)N bits from the mass identity for proposals. This bounds the output alone.

[Indexed.first](../ATL/Encoding/RelationIndexed.lean) starts at a raw B-bit comparison word for cap K. Its exact first terminal state is rejection off the permitted language, or two reversed menu tables, restored masks, the two unary start fields and the earlier seed bank. The previous clock increases by at most 1 + 2(B+1) + 1 + Rows.budget(384 B^(K+3)). The middle pass produces two masks from the single reversed input. The groupers run simultaneously on distinct tapes. The number of active players need not equal K. Generating the update instructions, installing the code and the lower bound remain open.

## Framed matrix reads

[Script.physical](../ATL/Encoding/RelationScriptCorrect.lean) lowers a derivation of t primitive actions and loop tests to exact first halt in 2(t+1) physical ticks. A fixed script has one control position per action or test plus a fence and a halt. Every action can inspect only the fifteen heads. Code generation here is static, independent of the two input games. The VM program being written is data and must still be charged.

[Framed.call](../ATL/Encoding/RelationFramedRead.lean) emits the read tag followed by the terminated unary address i·r+j using (4r+6)i+4j+6 script steps. It restores the raw width counter and both terminated indices, with arbitrary unread tails and preserved loop registers. Mirroring the two input ports exchanges the indices while retaining width r. For the reverse clause the challenger supplies j and the responder supplies i. The matrix remains q by r.

## Nested move tests

For each source group x find a target group y such that every destination v of y is matched by some destination u of x. The [four loops](../ATL/Encoding/RelationNestX.lean) log visited fields and restore both input streams. A counter per quantifier delays the postfix gates until the neutral literal has been emitted. [Nest.forward and Nest.reverse](../ATL/Encoding/RelationNestTest.lean) identify every emitted bit with the existing Expr language, including the same destination order and the original right stride in reverse. They cover arbitrary finite lists, even empty groups. Actual moves and their reply sets in the comparison games are nonempty.

[Nest.bound](../ATL/Encoding/RelationNestCost.lean) uses a common upper bound N on state counts, width, group counts and group lengths. It charges every action and loop test including rewind. The uniform clock Nest.budget N has degree six. Script.physical gives at most 2(Nest.budget N + 1) physical ticks for a standalone clause on forward row streams. This is separate from semantic matrix queries and the work of advancing between cells.

## Physical comparison stage

[Cell.first](../ATL/Encoding/RelationCellDriver.lean) reads the old pair, writes the forward expression, writes the reverse expression or literal true and emits the two enclosing AND gates and store in postfix order. The reverse writer is mirrored with the two suffixes exchanged. [Cursor](../ATL/Encoding/RelationCursor.lean) logs every bit of a row while increasing its unary index. It can reset both index and stream. [Sweep.first](../ATL/Encoding/RelationSweepStage.lean) pays for every cell, every cursor advance and reset and the four-bit barrier. The exact output is cycleBits pushed above an arbitrary existing output. Both forward menu streams and the original width are ready for another sweep.

With N bounding both state counts, the number of proposals per state and the length of each proposal, [Sweep.bound](../ATL/Encoding/RelationSweepCost.lean) gives an explicit degree-eight bound on simultaneous physical ticks. It is the price of generating one stage. The interpreter already has a separate theorem about executing it with a previous and a next matrix.

## Physical decision and cap separation

[RepeatCount.first](../ATL/Encoding/RelationRepeatCount.lean) creates q·r unary marks by repeated scans of the restored right width. [Stages.generated](../ATL/Encoding/RelationRepeatStage.lean) consumes the marks, appends the matrix stages to the actual seed and emits the final address. The [pair driver](../ATL/Encoding/RelationPairDriver.lean) reverses both grouped tables, routes the resulting program through a final charged reversal and feeds the interpreter. It obtains the answer from one tape cell.

[Pipeline.terminal](../ATL/Encoding/RelationPipelineVerdict.lean) gives first halt within [budget](../ATL/Encoding/RelationPipelineClock.lean) on every binary word. Reject precisely when no legal encoding with at most K players exists. Otherwise return the bit for existence of a single label-preserving relation covering the designated pair and matching the supplied coalition forward, also backward on the transpose when requested. A failed comparison returns false. [Pipeline.uniform](../ATL/Encoding/RelationPolynomial.lean) proves that for every K there is an exponent d valid for both modes and every B-bit input, with first halt by (B+2)^d simultaneous ticks. The algorithm uses fixed local tape banks and static wiring. The proof does not package this driver as Complexity.Machine or derive Complexity.InP. A general Driver alone has neither finiteness nor locality built into its type.

[Pipeline.separation](../ATL/Encoding/RelationPipelineLower.lean) quantifies over any C, d and threshold. For some n, the same reduced legal self-comparison of size B = 46n+37 exceeds the threshold and takes more than C·B^d ticks at cap n+1, for every mask and either mode. The compulsory reversal of the left menu alone pays for at least 2^(n+1) replies. The answer is always true. This is a lower bound for this implementation only. [AHKV98 pp. 4, 9 and 16](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf#page=4) fixes the agents for complexity. The example changes that parameter.

## Claim games for both comparisons

In the [serial graph](../ATL/Encoding/RelationChoice.lean) each arena state s has two base vertices. Only the right base carries the loss bit when s is bad. A pin carries the branch identity (s,i) and points to the corresponding child base. Universal states offer all pins on each side. Equality of labels forces the matching branch. At an existential state both sides offer every indexed question. The left side also offers an unindexed question. A response i to that extra question tests child i across the two bases and matches every other child identically. Common questions can always match themselves, including in the reverse direction.

[Reflection](../ATL/Encoding/RelationChoiceProof.lean) works for either mode on an arena with a default move at each state and exact branch equality. The base pair is related exactly when some invariant contains s, avoids bad states and is closed under all moves at universal states and some move at existential states. This tests safety. A safe infinite loop need never reach a target. For the [cell-claim game](../ATL/Encoding/RelationChoiceClaim.lean), the root has depth 2H+3, claims have depth 2t+1 and challenges 2t+2. Both terminals have depth zero and every nonterminal move decreases depth. Hence avoiding loss suffices to win. For a machine deciding L within (n+2)^k steps the root test is equivalent to membership in L.

A [presentation](../ATL/Encoding/RelationChoiceSerial.lean) checks the initial pair, cross-graph equality of labels and exact local successor coverage. Repeated neighbours and multiple representatives are harmless. [Transfer](../ATL/Encoding/RelationChoiceHard.lean) then uses the existing one-player full-coalition encoding. One log-space map per fixed machine and exponent, producing such words on every input, would suffice for both modes at every positive cap. The theorem leaves this map as a hypothesis. The tag alphabet can grow with the arena. Page 6 of [AHKV98](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf#page=6) compares systems over common propositions and agents. A hardness result with a fixed proposition alphabet across all inputs would require a further argument.

[Erasing branch tags](../ATL/Encoding/RelationChoiceWitness.lean) can let a forward match answer a bad branch with a good one. The [six-vertex regression](../checks/RelationChoice.lean) returns false in both modes with tags and true only in the forward mode without them.

[Numbering](../ATL/Encoding/RelationChoiceIndex.lean) reuses the [count of transitions](../ATL/Complexity/ClaimSize.lean) D and [state count](../ATL/Complexity/ClaimIndex.lean) S. The dependent pairs of a state and a legal choice are in bijection with Fin D, including distinct choices with the same destination. The root choices come first, then the two terminal choices, then the two product blocks for claims and challenges. Each state supplies its two bases and its unindexed question. Each tag supplies its two pins and its indexed question. This gives a bijection with Fin (3S+3D), including unused vertices. The challenge block is empty when H = 0. No part of this count is an output clock.

## Numbered comparison words

The [color](../ATL/Encoding/RelationChoiceLabels.lean) tests loss at zero and the tag numbered j at j+1. The [row construction](../ATL/Encoding/RelationChoiceRows.lean) visits choices in numerical order, placing the extra question first. Both graphs use the same rows and start at 0 and 1. For a machine deciding L within (m+2)^k, `reduction_iff` identifies membership in L with acceptance of this concrete word by either comparison at any positive player cap.

For each state of arity d, its two bases and unindexed question contribute 3d successors plus one at existential states. The d tags each add two pin successors and d answers. [Summing](../ATL/Encoding/RelationChoiceDegree.lean) includes both terminals. Write E for this sum, q for 3S+3D, p for D+1 and w for indexWidth q. The [exact length](../ATL/Encoding/RelationChoiceSize.lean) is p+4+2(q+1+w+q(p+1)+E(3+w)). For fixed machine dimensions p, q and E are O((H+1)²). The word length is O((H+1)⁴), hence O((m+2)^(4(k+1))) at the chosen deadline. This charges all label bits.

## Root row writer

[Sequential output](../ATL/Encoding/RelationChoiceStream.lean) visits both tables in increasing order and emits a singleton per edge. A pin at time zero may inspect one input bit. All other rows are independent of input contents at a fixed horizon. The arbitrary consumer and intermediate arithmetic have no space restriction.

[Headers](../ATL/Encoding/RelationChoiceHeaders.lean) uses five registers. The [marker](../ATL/Encoding/RelationChoiceMarker.lean) reserves the leading bit above every destination. Each root choice j sends the question numbered 3S+3j+2 or the left pin numbered 3S+3j. The extra question has number two. The [address loop](../ATL/Encoding/RelationChoiceGroup.lean) streams the corresponding fields in symbol and control order within each address.

[Root.complete](../ATL/Encoding/RelationChoiceBoot.lean) reaches its first halt at input zero and work marker five with a cleared address register. The six-slot peak is bounded by (4+6(3c+2)) floor(log₂(m+2)). The same machine works on every word at the fixed dimensions and exponent. Root.Printed.append supports restoring calls at that marker. Root.prefix_space identifies the exact prefix of reductionWord.

## State rows and root tags

The [state schedule](../ATL/Encoding/RelationChoiceOrder.lean) starts after the root and two terminal triples. Every state has two bases and one unindexed question. With S states the first tag vertex is 3S. A tag at index u occupies vertices 3S+3u through 3S+3u+2. Its two pins have a false loss bit and exactly one true bit at coordinate u+1. The question has no true coordinate. Its only right reply is at the selected menu position.

[IndexedRepeat](../ATL/Complexity/IndexedRepeat.lean) emits a constant word once for each earlier or later group. The [four bands](../ATL/Encoding/RelationChoiceBands.lean) identify the exact label coordinates for root, terminal, claim and challenge pins. [Pins.root_run and Pins.terminal_run](../ATL/Encoding/RelationChoicePins.lean) also verify the singleton edge to the base on the same side. [Questions.fixed_run](../ATL/Encoding/RelationChoiceQuestions.lean) handles indexed replies when the menu is fixed and its address plan is correct.

The [six-register prefix](../ATL/Encoding/RelationChoiceCut.lean) stops after the first address. [NestedAddress](../ATL/Complexity/NestedAddress.lean) saves the outer counter from slot four in slot five. The [inner scan](../ATL/Complexity/NestedWalk.lean) reuses slot four for replies, then clears it. Restoring the outer counter recovers the original tape. [Questions.dynamic_run](../ATL/Encoding/RelationChoiceDynamic.lean) checks both the address and the finite symbol and control positions.

[RootTags.split](../ATL/Encoding/RelationChoiceRootTags.lean) cuts the left table at 3S+3R where R is rootCount. [RootTags.complete and prefix_space](../ATL/Encoding/RelationChoiceSeven.lean) give first halt on the exact prefix, input cursor zero, work marker six, both addresses zero and a space bound of (4+7(3c+2)) floor(log₂(m+2)). The coefficient c is fixed before the input word. The machine is independent of the board at this cut.

## Terminal tags

[TerminalTags.schedule](../ATL/Encoding/RelationChoiceTerminalTags.lean) places Win and Lose at 3S+3R and 3S+3R+3. If a triple starts at z, its pins lead to the left and right bases of the same terminal. The indexed question at z+2 leads to z+1. The proof uses the singleton menu to identify the reply. The tag label on the two pins is identical, and the question carries only zero bits in its label.

TerminalTags.complete chains both triples from the preceding first halt. TerminalTags.split identifies the resulting prefix of the full output. TerminalTags.prefix_space preserves the seven-register bound. TerminalTags.claim_pin gives the next block's pin indices relative to 3S+3R+6.

## Time-zero claim tags

[SeedTags.run](../ATL/Encoding/RelationChoiceSeedTags.lean) starts at marker five with a live pair counter q of time zero. The pair index equals its circular address. LiveProbe.inspect supplies the zero test and optional input bit. SeedRows.seed_eq recovers the initial cell, including the initial control at position zero and a blank symbol beyond the word. For each proposed cell x and triple u, the two pins lead to bases 3 and 4 on equality or 6 and 7 otherwise. The question still distinguishes u from every other reply in the menu.

The routine restores the tape and visits all cells and triples at that address.

## Initial sweep and positive claims

Let W be the circular width, C the cell count and T the triple count. Each pair contributes 3CT rows. [SeedScan.pair_interval](../ATL/Encoding/RelationChoiceSeedScan.lean) gives the consecutive interval for every pair. The initial sweep covers W such intervals and restores the tape at marker six. SeedScan.prefix_space extends the blank-tape logarithmic-space prefix through that entire sweep. At horizon zero the cut coincides with the end of the left table.

[PositiveTags](../ATL/Encoding/RelationChoicePositiveTags.lean) numbers the remaining claim pairs by j from zero to HW exclusive. Their actual pair index W+j advances time by one and preserves the address. A correct proposal leads to the challenge for j and the proposed triple. Every other proposal leads to Lose. Both preserve the pin side. After these claims exactly nine rows per challenge remain in the left table.

## Left table and right frame

[PositiveWriter](../ATL/Encoding/RelationChoicePositiveWriter.lean) moves W groups into the left margin and leaves HW groups. Adding four strides to both clock coefficient and bias advances a plan by W = 4(H+1). The pin target still uses j. [PositiveScan](../ATL/Encoding/RelationChoicePositiveScan.lean) restores the bank after all proposals. The schedule is empty at H = 0. Physical loops use PairLimit.positive for machine deadlines.

[ChallengeTags](../ATL/Encoding/RelationChoiceChallengeTags.lean) exhausts the remaining nine rows per challenge. [ChallengePins](../ATL/Encoding/RelationChoiceChallengePins.lean) visits the circular neighbour only during the destination field. Both rotations preserve time and are undone before the next row. [ChallengeScan](../ATL/Encoding/RelationChoiceChallengeScan.lean) proves the blank-tape prefix through the last left row.

[SecondTable](../ATL/Encoding/RelationChoiceSecondTable.lean) identifies the shared row sequence. [Frame](../ATL/Encoding/RelationChoiceFrame.lean) writes the separate right frame with start one. Next compose the state routines lifted from marker five with all tag scans at marker six. Chain the frame and body onto ChallengeTags.complete, use SecondTable.output_eq and RootTags.space_bound, then supply reduction_presents to discharge Writers.

## Comparison hardness and finite sweeps

The [body](../ATL/Encoding/RelationChoiceBody.lean) lifts the state calls one marker and reuses every tag scan. The [writer](../ATL/Encoding/RelationChoiceWriter.lean) appends the right frame and this body to the left prefix. For each fixed machine and exponent, a single bank coefficient c suffices on every input of length m. First halt occurs with the exact reduction word and measured space at most (4+7(3c+2))⌊log₂(m+2)⌋.

[Simultaneous hardness](../ATL/Encoding/RelationChoiceLower.lean) uses one map for both directions of comparison and every positive player cap. At cap zero no legal pair can pass, so even the universal language has no such reduction. The [output](../ATL/Encoding/RelationChoiceAnswers.lean) always has one player and equal state counts. False instances give a genuine negative bit. Complement closure of P gives hardness of the explicit negative language too. These are repository results for the listed words, related to [AHKV98](../BIBLIOGRAPHY.md#ahkv98) Theorems 3 and 8. The proof uses a growing proposition signature. The original upper bounds do not establish machine membership for this encoding.

[Finite sweeps](../ATL/Complexity/DoubleSweep.lean) use encoded control and column types. A pass marks its first cell and turns at the first blank. The [live path](../ATL/Complexity/DoubleSweepPath.lean) takes 2(m+1) ticks from m columns, including m = 0. Each pass adds a column. For d passes the [first halt](../ATL/Complexity/DoubleSweepTime.lean) costs d(2m+d+1) ticks. Applying this bound to the comparison driver requires a finite implementation of its transitions.

## Routed stacks and postfix evaluation

[Columns](../ATL/Encoding/RelationStackColumns.lean) encode a bank of binary stacks with the top row first. Each output chooses an old stack or an empty source and a keep, pop or push operation. The [forward pass](../ATL/Encoding/RelationStackSweep.lean) remembers the previous column and the reverse pass remembers the next one. This handles simultaneous commands, even when two lanes read the same source. The blank at the end makes space for a push into a full stack. [Finite codes](../ATL/Encoding/RelationStackCodes.lean) depend only on the lane set and finite control. Filtering an input lane agrees with its columns for every word exactly when that lane keeps one symbol per input bit or is always empty.

The [bank compiler](../ATL/Encoding/RelationStackBank.lean) maps the fifteen fields to finite lanes. From an installed local state, a first halt after t physical ticks has even t. A final top-cell observation gives d = t/2+1 passes. The [specialization](../ATL/Encoding/RelationStackVM.lean) uses the eighteen control states of the postfix evaluator.

[Termination](../ATL/Encoding/RelationStackFuel.lean) uses the potential 6|menu| + |left| + 2|right| + 2|out| + rank(pc). Every live step decreases it. From an m-bit program there are at most 6m+1 local steps. The total language observes the Boolean stack with false as the default. Malformed instructions can fault and the bit on a fault is not a validity test. Only generated code for legal pairs receives the semantic identification. A polynomial evaluator on such programs leaves compilation of the original input to be accounted for.

## Loading and writing comparison cells

[Stage composition](../ATL/Encoding/RelationStackLink.lean) keeps the current stacks and charges the transfer. The [loader](../ATL/Encoding/RelationStackInstall.lean) sends a reversed program through Copies.send and moves its left copy to the evaluator menu. For generated code twice the sweep count is Pipeline.loadTime + 3. This includes the final observation. For arbitrary words the bit still denotes the postfix result, including on faults.

The [prefix criterion](../ATL/Encoding/RelationStackPrefix.lean) requires an actual finite generator on raw words. It must reject disallowed inputs or reach exactly the reversed program for the permitted instance. Each lane grows by at most one bit per sweep, so a d-step prefix on m bits leads to at most 8d + 7m + 4 sweeps in total. The empty cap is settled directly. The criterion has no positive-cap instance yet.

The [point script](../ATL/Encoding/RelationStackPoint.lean) appends the address of the queried pair, then hands off to the loader. [Saved lanes](../ATL/Encoding/RelationStackFrame.lean) allow the [cell writer](../ATL/Encoding/RelationStackCell.lean) to exchange both address headers for the menu streams and restore them after writing. The [cursor operations](../ATL/Encoding/RelationStackCursor.lean) protect the other cursor, width and accumulated output. The [combined step](../ATL/Encoding/RelationStackWide.lean) writes one instruction and advances the right cursor on twenty lanes. It is valid for arbitrary logs and arbitrary remaining stream tails.

## Comparison from prepared tables

[Extra lanes](../ATL/Encoding/RelationStackExtra.lean) allow a generator to leave arbitrary auxiliary data at handoff. The continuation cannot read those lanes. The membership criterion still requires a finite generating stage, an input alignment proof and a polynomial time bound on all words, including rejections.

[Column iteration](../ATL/Encoding/RelationStackLoop.lean) tests symbol presence. A false delimiter starts a valid empty menu and only a blank signals the end. Each iteration writes the instruction and advances the column cursor. The theorem covers any numbered suffix with an arbitrary prior log and output. Twice the sweep count is the original column clock plus six per column and one for the final test.

[Row iteration](../ATL/Encoding/RelationStackLines.lean) rewinds the right cursor before each left advance. The [round](../ATL/Encoding/RelationStackRound.lean) restores the left cursor too and emits the four barrier bits. For tables of sizes q and r the output is exactly the reverse of cycleBits followed by the old output, and both tables are ready for reuse. Twice the round cost is Sweep.time + (6r + 8)q + 2. The [countdown](../ATL/Encoding/RelationStackIter.lean) uses three more lanes for the counter and the two query headers. It consumes one unary symbol per round and tests even a zero counter.

The [prepared controller](../ATL/Encoding/RelationStackPrepared.lean) starts with forward menu streams, reversed seed bits, the unary width, qr in unary and two terminated headers. It runs qr rounds, routes the saved headers to the final read and evaluates the resulting program. For both modes, prepared_first proves the first answer equals VM.decision. Only prepared_iff uses legality to identify that answer with Related. The exact cost is

    2 * preparedSteps = Pipeline.stagesTime + 1 + Pipeline.loadTime
                        + qr * ((6r + 8)q + 4) + 7

The left side counts two per sweep. The right side uses the physical pipeline clocks. Actual one-tape time also depends on the width of the bank on entry. The result starts from preparedData, so it leaves the cost of constructing that bank from the input word open.

## Comparison from the indexed output

[Menu reversal](../ATL/Encoding/RelationStackMenus.lean) pops both streams concurrently and freezes an accumulator when its input is exhausted. The final sweep routes both accumulators and writes two zero headers. The cost on lengths a and b is max(a,b)+1, including two empty streams.

[Counting](../ATL/Encoding/RelationStackCount.lean) runs RepeatCount.build on unary q and r. The script restores the width, leaves qr in unary and protects the seed, menus and two addresses. One further sweep moves the product into the counter and retrieves the seed. [Index routing](../ATL/Encoding/RelationStackIndex.lean) takes the seed bank, reversed menus and two query headers. The physical projection after routing is definitionally equal to Pipeline.forward applied to Indexed.answer. Twice the suffix sweep count equals Pipeline.remaining plus qr((6r+8)q+4)+11. Both state counts are bounded by the input length, so the additional term is polynomial.

[Finite composition](../ATL/Encoding/RelationStackSuffix.lean) numbers every control state and each lane. A suffix has a proof of its answer and a polynomial clock on legal instances under a fixed cap. Further stages may preserve extra lanes or prepend a bounded computation. Only the raw input stage must handle all words. It must reject disallowed words and deliver exactly the specified bank on permitted inputs. That last obligation still requires validation and all preceding transformations.

## Comparison from label streams

[Routed programs](../ATL/Encoding/RelationStackRouted.lean) shield saved lanes during a local computation. Two additional sweeps pay for observing the terminal control and routing. [Rows](../ATL/Encoding/RelationStackGroup.lean) execute Cut, Layer, Copies and Gather, with empty grand masks and tails where required. [Batch execution](../ATL/Encoding/RelationStackBatch.lean) repeats that computation for every row. [Both boards](../ATL/Encoding/RelationStackBoth.lean) share a restored mask and retain both grouped menus. [Unary input](../ATL/Encoding/RelationStackNumbers.lean) connects this computation to indexing.

[Field conversion](../ATL/Encoding/RelationStackField.lean) reads lists of binary fields. [Four conversions](../ATL/Encoding/RelationStackFour.lean) keep separate widths for the two boards. The [binary boundary](../ATL/Encoding/RelationStackBinary.lean) and [label boundary](../ATL/Encoding/RelationStackSeed.lean) each have a physical projection and a polynomial clock. The label writer constructs the reversed seed before any binary fields are consumed.

## Fixed cap comparison on arbitrary words

[Unpacking](../ATL/Encoding/RelationStackUnpack.lean) reads each translated board with the other board protected. One exchange and a final routing sweep preserve both point fields and the reversed coalition mask. The two reads cost at most twice the unpacking budget plus six sweeps.

[Model validation](../ATL/Encoding/RelationStackModel.lean) compiles the twenty fields of a model deck. A fault rejects before the next stage. [Two calls](../ATL/Encoding/RelationStackModels.lean) cost at most W + 4 where W = 384 n^(K+3). The proof uses the separate bound of W on twice each local running time. [Splitting](../ATL/Encoding/RelationStackSplit.lean) restores the shared header and both inputs within 3n + 5 sweeps.

[Reading](../ATL/Encoding/RelationStackRaw.lean) starts with the word on one lane and writes K marks. Each serial step pays for the basic command and the conditional patch, even when the latter leaves the bank unchanged. This costs at most K + 26n + 4 sweeps. [Composition](../ATL/Encoding/RelationStackValidate.lean) handles every word. Only a permitted word starts the comparison suffix. [Classification](../ATL/Encoding/RelationStackComplete.lean) combines the resulting upper bound with the same log-space reduction for both modes. At cap zero every word is rejected.

## Scope of the fixed-cap result

For classical ATL the [family characterization](../ATL/Model/CoalitionFamily.lean#L43) uses just the coalitions admitted by the syntax. Requiring all coalitions recovers alternating bisimulation on CGSs. Testing only A in both directions need not preserve a modality for the complement of A. The [five-state pair](model-representations.md#which-coalitions-must-be-matched) and [source determinacy](#source-determinacy) qualify the comparison with [AHKV98, Theorems 6 and 9](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf#page=14). The catalogue records the relationship for classical ATL. It makes no claim to a proof of the full ATL* statements.

For the comparison problems in Theorems 3 and 8, the [word classification](../ATL/Encoding/RelationStackComplete.lean#L35) is per fixed cap. The [common reduction](../ATL/Encoding/RelationStackReduction.lean#L20) always outputs a legal one-player pair. At cap zero every word is rejected. [The boundary family](../ATL/Encoding/RelationStackBoundary.lean#L33) tests the two sides of the cutoff with the same word. The [clock separation](../ATL/Encoding/RelationStackTapeLower.lean#L75) concerns the named machines. It gives no lower bound for all decision procedures.
