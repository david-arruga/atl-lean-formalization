# Why these proofs are in the library

[Current checkpoint](../ESTADO.md) · [Theorem catalogue](../THEOREM_CATALOGUE.md) · [Verification history](../PROGRESS.md)

This record explains the mathematical purpose of the implementation choices. The catalogue tracks the status of the statements. The verification history records which checks ran. Revisit an entry when an assumption changes or a proved implication makes a second route unnecessary.

## ATL27-08 · What does one variable cost?

The countable vocabulary has no supplied unary maximum. A direct conversion of a distant name to a unary alphabet could destroy the time bound. [First occurrence](../ATL/Complexity/SparseRank.lean) uses positions of whole records, including repeated names. The [decoder](../ATL/Complexity/SparseDecoder.lean) independently checks the word language. These choices separate a proved polynomial translation from a semantic renaming. A common action set also permits infinite menus. The [menu argument](../ATL/Satisfiability/SingleMenus.lean) may change the model, which suffices for satisfiability.

The [global guard test](atl27-08.md#a-limit-of-the-attachment-argument) explains why granting an extra joint action is insufficient for one possible direct adaptation. The block proof uses its marker only at boundaries. [Checked dependencies](../checks/SingleDependencies.lean) distinguish the auxiliary enumeration of finite plans from the recovery argument actually used.

## ATL27-07 · Which observations determine a continuation?

The [source port](atl27-07.md#sat-022) simulates one live tick per instruction. The input flag distinguishes both markers even on the empty word. Work tracks distinguish an absent left neighbour from a stored blank. Output reversal is a paid pass. This construction keeps the reduction relation unchanged.

For [arbitrary ATL](atl27-07.md#sat-023), an outsider may choose a branch before a coalition acts again. Its members need a plan indexed by observed successor states. A predetermined action sequence fails on the [copying example](../checks/BlockObservation.lean). A single boundary test on every translated subtree keeps the physical printer local and rules out hitting the goal of U too early. The [primitive grammar](../ATL/Complexity/BlockPrimitiveReduction.lean) reserves one slot for falsity. That extra slot belongs to the source serialization only.

## ATL27-06 · Which choices must be shared?

In [flat satisfiability](atl27-06.md#what-a-universal-word-requests), the root labels and the truth of every strategic occurrence must be fixed before any profile is selected. Voting by occurrence address keeps disjoint positive requirements simultaneous. A challenge can test a proper coalition by choosing high votes outside it. There is no outside vote against the grand coalition, so every path must refute each of its negative requirements. A failed until also needs a witness to preserve failure under time compression. The first goal or guard violation handles both polarities, with goal taking precedence at a tie.

[One-letter markers](atl27-06.md#one-letter-serial-markers) can share the same chain because each source letter is identified by its distance to a unique true vertex. The inverse reads labels before removing marker edges. A closed complement prevents a path from returning through a discarded vertex. This is a serial graph argument. It does not resolve the intermediate-coalition problem of SAT-023.

[Three stages](../ATL/Complexity/MarkerStages.lean) show that the words and time bounds fit together. The catalogue requires a single timed transducer. [SourcePort](../ATL/Complexity/MarkerSourcePort.lean) suffices because the existing direct scan already emits the destination in its final signature.

## ATL27-05 · What can one challenge verify?

The [guard reader](atl27-05.md#from-arbitrary-bits-to-a-destination) separates bounded movement from validation. A synthetic bit can keep a total stack run moving. Requiring a real token at every live boundary makes it impossible to complete a truncated field that way. Once there are no pending operands, the rest belongs to the caller. This is why a guard reader can be used inside a row and still preserve arbitrary suffixes.

For [adaptive hardness](atl27-05.md#why-earlier-negative-answers-cost-one-level), an adversary can challenge a single signed answer or a computation. A wrong earlier answer must be exposed whichever value is correct. Positive claims recurse at the same depth through strong until. Negative claims use the only occurrence of the previous formula. This keeps printing polynomial and lets a single word serve both readings of the binary strategic node.

The next [flat X reduction](atl27-05.md#sat-026-on-tight-flat-x) has a different dependency. The last existential assignment may depend on the universally chosen bits. The tableau should witness acceptance. Retain the positive inner signature requirement when instantiating the typed theorem and price each membership mask on the tape.

## ATL27-04 · Which information may a gate read?

A top-down simulation would have to reconstruct a variable return stack at every hypothetical oracle history. [Residual lengths](atl27-04.md#physical-adaptive-evaluation) supply a strict order on both children, including the left child when its suffix contains the right child. Begin with a single negative legality query. This avoids treating a successful parse as proof of the singleton law. The local rule is now a parameter with a physical implementation proof. The same scheduler handles R after an explicitly charged change in the interpretation of binary nodes. A [separating example](../checks/ATSWideComplete.lean) prevents conflating the two languages.

For [implicit games](atl27-04.md#mc-010-on-ordered-guards), choose complete position vectors independently and project by coalition membership. Every assignment maps to a legal profile even when the universal string is malformed. A first-match program can be folded from the end without expanding the tail twice. A local interpreter run assumes prepared inputs, so the raw word implementation needs a separate proof.

## ATL27-03 · What the promise buys

The [two ordinary writers](atl27-03.md) land inside their promises for every input, so any extension agreeing there inherits hardness. In the other direction, a [clock](../ATL/Complexity/ATSPromiseDeadline.lean) can force termination outside a promised family without checking that the instance belongs to it. This supplies one extension. It does not prescribe the answer of the total language. Full listed model checking must handle malformed syntax and failure of the singleton law separately.

An output-length estimate leaves the computation of each bit uncharged. [Independent indexed calls](../ATL/Complexity/ATSFlagRange.lean) instead pay for copies, the body computation, scratch erasure and concatenation. This lets the same tableau and clause routines serve both physical reductions.

## ATL27-02 · Why check an invented history?

A sequential verifier can receive earlier replies which no real run would produce. It must still be a polynomial-time predicate on its entire domain. [Replay](../ATL/Complexity/ATSAdaptiveHistory.lean) follows those replies without demanding certificates for them. The current question has its own witness limit. This gives a local equivalence at every position. Consistency then identifies the actual transcript. [The converse](../ATL/Complexity/ATSAdaptiveEquivalence.lean) commits the questions through the physical oracle buffer, with one verifier-dependent oracle fixed for all inputs.

A separate issue is the cost of emitting the reduction. Counting indexed accesses cannot establish a tape clock. The [retained stream interface](../ATL/Complexity/ATSRetainedTargets.lean) lets the output machine recover its dimensions from the rows. The remaining program must still produce those rows from the verifier and the word. [Scope and bounds](atl27-02.md).

## ATL27-01 · Where is the promise used?

On a valid ATS, a predecessor question needs a single witness. On an arbitrary binary input, rejecting every violation of singleton intersections introduces a global check. The [binary algorithm](atl27-01.md#which-queries-are-made) first rules out an empty intersection with SAT and detects pairs of common states separately. Its first batch precedes every formula-dependent query. The [one-step theorem](../ATL/Complexity/ATSPreEquivalence.lean) retains its validity premise.

A single successful computation of a deterministic verifier supplies the local tableau for a positive SAT answer. An adaptive sequence also needs exact earlier answers. The [prefix construction](atl27-01.md#from-machine-verifiers-to-questions) keeps presence and value separate. This prevents a local assignment from replacing a negative earlier answer by an invented one. The polynomial indexed reductions remain distinct from the physical transducers used by the machine library.

## ATL26-03 · Which quantities control the reduction?

[REP-005](atl26-03.md) compares bisimilar targets with variable signatures. An entry containing a whole joint profile can cost one, or the representation can charge each coordinate. The verified upper and lower bounds show why this choice changes the linear comparison. Keep the source claim intact and attach the precise cost hypotheses to its evidence.

[MC-011](ats-predecessors.md) uses the successor set determined by full profiles. The empty coalition tests whether every location really is reachable in one step. The two-state example distinguishes the two readings even for a nonempty coalition. Verify witnesses by scanning listed proposals and keep the generic compiled checker as an independent semantic comparison. Counting its complete profile enumeration would spoil the intended polynomial upper bound.

## Input size and the cost of a uniform claim

26 December 2026 · [Tree clock, circuits and representation bounds](atl26-02.md)

A count of the legal relations does not explain the cost of producing or comparing them. The solver caches the lists and passes the same cache to all sweeps. Its correctness statement concerns acceptance before alphabet projection. This couples the indexed estimate to the intended problem.

For a predecessor row the coalition mask can select disagreements directly. The short ambiguous input shows why varying dimensions require either an external layout or an encoding. Keep circuit generation complexity separate from evaluating a fixed circuit.

For the guarded translations, the one-entry dummy game only tests a particular implementation. To test all target games, use the [independent bit choices](satisfiability-upper-bounds.md#sharp-bounds-for-independent-choices) at a root. Bisimulation transports each singleton guarantee. Combining choices forces an entire cube of distinct successors. Counting the edges by the earlier successful guard supplies the missing player factor. This is a lower bound for occurrence-counted guard trees with unit source entries. A keyed description already pays for the coordinates. Preserve both statements when pricing packed input and action renaming.

## Tests that preserve the distinction between procedures

26 December 2026 · [Terminal marking and tree nonemptiness](atl26-01.md)

A missing negative index and an omitted true target require different arguments. Saturation supplies the empty-coalition dual on the original labels. The guard forces additional choices by changing the input. Record both conventions and keep the original closed seed as a test against silently substituting the prepared procedure. In the independent automata route, the letter must be shared at an address. The outstanding set allows copies of a state to share a representative while retaining a decreasing bound. Record logical probes separately from the work needed to enumerate and access their arguments.

## Keeping the source rules visible

25 December 2026 · [Proofs and source tests](atl25-02.md)

A map with linear output can still hide a costly validation step. The serial translation therefore recognizes the word before output. Two binary tracks suffice for the atom bound and the remaining operands. The finite control proof gives access to the existing space-to-time argument. This closes the arbitrary-input transfer independently of the direct reduction from machines.

The GS09 comparison keeps implication primitive to let label membership express the actual expansion rules. Semantic Boolean equivalence would erase the distinction between choosing a disjunct and deriving membership by other rules. A signed vocabulary controls all expansions. It cannot make a requested true disjunct survive inclusion minimization. Keep the two issues separate and retain the original graph when working on positional extraction. Switching to all saturated sets would change the decision procedure.

## From the Moore comparison to shared elimination

25 December 2026 · [Proof details](atl25-01.md) · [Status](phase-one-priorities.md)

A uniform product witness does not by itself specify the Moore class. Keep dependent local carriers and state-dependent counts in the statement. The agreement lemma makes the quantifier order testable. For the finite evaluation game, keep strategy choices separate from regions and let negation exchange the players. This exposes the controller of G and yields a finite refutation rank for failed safety. In the tree proof, that rank and the until layers rule out perpetual postponement. Signed subformulas suffice because same-letter expansions are inlined. The finite DNF construction settles language equality and leaves its representation cost to SAT-030.

The existing matching recurrence already had the advertised exponent. The missing link was an execution that projects both the next family and the charge from one shared collection of computations. The matching-call unit excludes the cost inside a match. Keep the REP-004 pricing decision unchanged.

## Where to resume after the cost comparison

24 December 2026 · Phase I · [Cost criteria](rep004-cost-tests.md) · [Moore comparison](phase-one-priorities.md#moore-synchronous-frames)

The forward clock can differ even with the same input and output lengths. Count the prefixes actually scanned. In reverse, the number of menu combinations can change at fixed length and set size. Both exact tests apply to the existing schedules. Neither chooses a price convention for LMO08. The remaining attribution question gives no reason for another machine.

For REP-006, control of the next coordinate is the invariant of interest. A row can have distinct outcomes for every profile even on a carrier that has no suitable product decomposition. Building a full product and projecting histories keeps the strategic quantifiers intact. Uniform moves suffice for the finite witness. The statement about classes needs a separate review of menu and state quantification.

## What counts as a translation

24 December 2026 · REP-004 · [Source matrix](rep004-acceptance.md) · [Standalone check](../checks/Rep004Acceptance.lean)

The literal and compact machines answer different questions. One choice per player somewhere in the game suffices for the activity theorem on bare bits. It does not suffice for a cubic literal frame in q+m. When many states can enter a state with many profiles, each incoming copy repeats its proposals at the output identifier width. The new family has one atom and every player can affect the next label somewhere. A simultaneous availability bound 2^k ≤ m together with p ≤ a(q+m) does suffice. Neither bound is a general premise of LMO08 Theorem 4.2.

For reverse translation, the polynomial factor in Model.onLists lets an exponentially bounded alphabet fit a single-exponential clock on a reduced listing. Completely free labels would still permit unbounded output at fixed structural size. These checks clarify when the existing proofs apply. They leave the source convention open.

## Retaining references during the restoring census

24 December 2026 · REP-004 · Block 1859 · Recovered and verified

The [recovery candidate](https://github.com/david-arruga/atl-lean-formalization/commit/7c512d5d4bf12fd6354d4dfa5537253ba531bbc1) addresses a missing input of Join.readback. An identical directory can accompany different starts or transition targets. A second observation of the original stream would need its own head and clock proof. The census already reads each target bit once on its outward pass and restores the entire input on return. A simultaneous write on successful target reads retains the ordered references, including duplicates. Saving only those reads keeps the reversal independent of the full row history. This requires a separate invariant and preservation through the later dictionary phases.

The [account and diagnostics](../sessions/20261224T040837-d8e653b4.md#exact-account) charge both command traversals, setup, selection, repetition, restoration, base changes and both saved fields. The cost depends on the signature and the output uses shared proposals. Keep the two directions of the source comparison separate. The initial replay was interrupted. The [recovery run](../sessions/20261224T050912-7a424306.md) completed all four stages on the original inputs. The [comparison](rep004-correspondence.md) identifies the conditions for the two literal clocks. Neither the controller nor another change of dictionary layout resolves the signature convention.

## The physical boundary of direct generation

24 December 2026 · REP-004 · Block 1858

The [physical radix driver](radix-driver.md) addresses an input assumption of RadixRow. Supplying a command stream would hide both repeated menu scans and the cost of each unary base. The restored profile census provides the last address width before the first row is compiled. A forward projection of its destination loop advances the base and head. Two delimiter invariants make this possible on the original bank. A third protects the suffix during dictionary emission. The observed tape determines the exact word accepted by the existing decoder when prefixed. The remaining fields depend on the starting point and the table values. Skipping those values cannot construct them. Keep the compact and extensional comparisons separate.

## Paying for the radix command stream

24 December 2026 · REP-004 · Block 1857

[Request preparation](radix-extraction.md) isolates the assumption that previously hid the selection and duplication of factors. The earlier Scanner reads expanded proposals. Its proof cannot establish a search on the original headers. A protected tape lets Labels retain the label prefix while Seek calls Select. Returning to the menu boundary lets the next stage reuse the same source. The price includes rewinding. The representation still shares proposals and labels, so this clock has no direct interpretation as the structural estimate of Theorem 4.2.

## Direct generation without a plain intermediate row

23 December 2026 · REP-004 · Block 1856

Filtering every profile for each action was unnecessary. Fixing a coordinate splits the mixed-radix table into ordered intervals. Proving list equality first protects the wire order and makes the typed index proof independent of the physical implementation. The [two row interfaces](direct-generation.md) separate an output-linear counter loop from the cost of deriving operands. One test for the distinction is action zero. A zero offset still needs a complete scan of the suffix factors. The exact clock difference retains this term.

The radix input repeats suffix factors and supplies the source base. The next step is to construct that input physically. Retain the original cubic route until a replacement is checked on the original words.

## The cost of the intermediate representation

23 December 2026 · REP-004 · Blocks 1847–1855

The previous output lower bound concerned the chosen word. A competing writer could change key names, reorder the players or duplicate a proposal. Compare [normalized start menus](../ATL/Encoding/ArrivalCommonNormalized.lean) under injections and charge the actual support size. This gives independent minima in both formats and separates the price of materializing an ordinary dictionary from the price of reading out a compact one.

The last destination can be written on the first step of the return. A one-bit delay and a blank second cell exploit this fact without length advice. The [online comparison](../ATL/Encoding/ArrivalCommonCausal.lean) covers arbitrary binary extensions. The [exact row comparison](../ATL/Encoding/ArrivalCommonOrderHalt.lean) concerns two prepared orders and gives no free permutation step. Both results preserve the original ATL scope.

The [diagonal family](minimum-and-readout.md#what-the-intermediate-stack-costs) motivates constructing common entries before generating ordinary rows. Any proposed direct implementation still needs an exact order proof, a count of the actual visits and a separate local-machine simulation. Keep the distinction between writing a reference and charging all memberships under the source convention.

## Physical construction of local references

23 December 2026 · REP-004 · Blocks 1841–1846

A short compact word alone gives no time bound for producing it. Keep the existing arrival machine and switch on its actual first halt. Share the output tape so the handoff costs one control transition. The [sharper accounting](physical-compaction.md#where-the-cubic-cost-occurs) charges even width computation linearly in the intermediate bits on generated tables. The last stage has tight worst-case order N²·indexWidth(N). The starting schedule already costs cubic time on one-player games. The [compact bit floor](../ATL/Encoding/ArrivalCommonFloor.lean) separately explains why improving that schedule alone cannot give the source proof’s stronger profile estimate for this output. The alternative of repeatedly expanding the dictionary has a provable [layout gap](../ATL/Encoding/ArrivalCommonStress.lean#L58).

The prepared row contract prepends output. Calling it once per key and transferring each result to a reverse buffer preserves key order after the final turn. A separate [ordinary output proof](physical-compaction.md#result-and-cost-convention) charges the last copy and rewind for consumers that expect cell zero. Both conventions preserve all signature positions. Neither prices the materialization of the extensional ATS.

## Local references and finite premises

23 December 2026 · Blocks 1836–1837

The diagonal for REP-004 repeats the same proposal for each one-action player. Dropping those players would change the signature. Instead [the compact table](arrival-wire.md#sharing-singleton-proposals) keeps their slots and resolves each locally. The numbered hits retain the identity of profiles. Exact table equality permits reusing the original covering bisimulation. Two separate families test the cost of literal repetition and the tight bit budget for the compact encoding.

DED-016 concerns a single formula. The [premise example](coverage-review-5.md#limits-of-completeness-for-sets-of-premises) tests the missing quantifier over finite subsets directly. A list represents a finite set and may repeat formulas. The existing conjunction and consistency interface handles every such list. For the size lower bound, starting reachability from the empty set counts the target itself as the first strict increase. This removes one otherwise unused state from the deadline. The example uses no infinitary proof calculus.

## Initial sweep and positive claims

22 December 2026 · EQ-006 · 1778–1779 · [982f3f28](https://github.com/david-arruga/atl-lean-formalization/commit/982f3f28995ad5c17ce8160e1580002dd0e65db3)

Reusing the circular scan preserves the seven-register first-halt invariant. The single-address routine reads the actual input, so prefix correctness uses the initial board of that input. The interval proof works for arbitrary boards.

At positive times the predecessor counter gives the challenge number directly. Using the current pair would require subtracting one width. The predecessor index instead shifts the claim label and question forward by one width. The challenge base also includes every initial claim state. Retain the constant contribution from the width at horizon zero when computing its address.

## Time-zero claim tags

22 December 2026 · EQ-006 · 1777 · [842e8b8e](https://github.com/david-arruga/atl-lean-formalization/commit/842e8b8ed56d78d2cae9089fbc8c3135acc0edfe)

At time zero the seed comparison depends on the address and proposed cell alone. Perform one input inspection outside both finite loops. Share the result across cells, then reuse the same terminal destination for every predecessor triple of a given cell. Keep the question indexed by the triple because its matching reply alone goes to a right pin. The board in the physical theorem is the source machine's actual initial layout.

## Terminal tags

22 December 2026 · EQ-006 · 1776 · [b5472bbb](https://github.com/david-arruga/atl-lean-formalization/commit/b5472bbbac764963dc2feb65559f284aa6e6c27d)

The two terminals have self-loops in the claim game. Each question in the comparison graph still needs an edge to the right pin. Reuse the left address from Terminal.address and add one after proving the singleton reply identity. Lift each entire three-row routine to marker six once. The tape returns unchanged, so both calls use the same saved addresses. This argument works for every board. At time zero a claim depends on the board seed, so the next writer must connect that dependence to the input.

## State rows and root tags

21 December 2026 · EQ-006 · 1757–1775 · [c4887c1b](https://github.com/david-arruga/atl-lean-formalization/commit/c4887c1b728c77a6024c7e6553db15382995fb56)

The selected root address and the address of a possible reply both vary with the input length. Unrolling a loop in finite control works for symbols and controls only. Use address zero to check the first group in six registers. For the general case allocate a seventh marker directly after the state rows. Save the selected address, compare it with each reply address and recover the original digits before advancing the outer loop. This also handles two distinct addresses with identical symbols and controls. The general writer starts at the state boundary and emits the first group exactly once.

For one-hot labels, a forward count emits the groups before the selected one. A descending counter stops when it reaches the live index, excluding that group. The resulting routine restores the original tape. The four tag ranges share this construction. The transition target of a time-zero claim still requires the separate input reader.

## Root row writer

21 December 2026 · EQ-006 · 1744–1756 · [02153f97](https://github.com/david-arruga/atl-lean-formalization/commit/02153f972518b26fcabab9fc49d25d112cffb359)

The unary fields share the form (aH+b)(H+1)+c. Generalize the existing state-count code while preserving its old theorem. Use direct zero and successor patterns for the one-hot coordinates to avoid iteration hidden in Fin.cases. Reuse the sixth register and group the choices by address, leaving the two fixed inner loops in control.

## Numbered comparison words

21 December 2026 · EQ-006 · 1739–1743 · [35924af2](https://github.com/david-arruga/atl-lean-formalization/commit/35924af2964f4bdd8733342c741119198b4b8d0b)

Use a loss bit and one coordinate per transition. The fixed player cap does not bound the number of propositions. Preserve every question and count both pin rows even when unreachable. The product weight identity separates the three copies of each state or tag without a permutation argument.

## Claim games for both comparisons

21 December 2026 · EQ-006 · 1732–1738 · [94fb2c92](https://github.com/david-arruga/atl-lean-formalization/commit/94fb2c92b1fcfb91818f9653bc2a0a57dedbc0ef) · [Claim games for both comparisons](coalition-refinement.md#claim-games-for-both-comparisons)

Use the existing bounded computation game for both reductions. Duplicate questions on the two sides to meet the reverse condition without strengthening an existential choice to a universal one. A decreasing rank justifies the safety interpretation. Require the future writer to produce a presentation using local data, without any assumption about the acceptance bit. Neither a semantic equivalence nor polynomial output size establishes log-space constructibility. Reuse the dependent transition count for tags to avoid padding every state to the largest menu. Keep indexed questions even when unreachable so that the numbering needs no reachability test.

## Physical decision and cap separation

21 December 2026 · EQ-006 · 1721–1731 · [500b1a11](https://github.com/david-arruga/atl-lean-formalization/commit/500b1a11f4902a05386b526159d1dd0ffafe92ee) · [Physical decision and cap separation](coalition-refinement.md#physical-decision-and-cap-separation)

Use the structural expression for the whole clock to quantify the polynomial exponent after fixing the agent cap. For the converse test, charge an actual physical pass on reduced menus, independent of the earlier probe count. Keep the existing one-tape class interface and the two log-space hardness obligations explicit. No claim that varying players make every algorithm slow follows.

## Physical comparison stage

21 December 2026 · EQ-006 · 1713–1720 · [8aeca592](https://github.com/david-arruga/atl-lean-formalization/commit/8aeca592dcafe758baf8077bad77b29dc729430e) · [Physical comparison stage](coalition-refinement.md#physical-comparison-stage)

Reverse simulation changes the role of each response stream but uses the same relation and width. Swapping the prefixes alone would consume the wrong suffix. Mirror the whole reverse writer, preserve the two live cursors and compare the emitted word with a single stage of the existing interpreter.

## Nested move tests

21 December 2026 · EQ-006 · 1704–1712 · [8e7f9e26](https://github.com/david-arruga/atl-lean-formalization/commit/8e7f9e26c457eab7c70de5e42035cf7d2174de0d) · [Nested move tests](coalition-refinement.md#nested-move-tests)

A flat count of probes loses the quantifier nesting. Use exact equality to the established right-associated expression, with an explicit neutral element even when a loop is empty. Reverse the typed lookup arguments only, keeping the storage layout fixed. Preserve the unread suffix at each nesting depth.

## Framed matrix reads

21 December 2026 · EQ-006 · 1699–1703 · [2d8e8b93](https://github.com/david-arruga/atl-lean-formalization/commit/2d8e8b931824657b7d10f1ca61cdb2b5e3a9792d) · [Framed matrix reads](coalition-refinement.md#framed-matrix-reads)

AddressWriter.first operates on isolated terminated indices. That did not justify indexing directly inside nested menu lists. Give the loop writer a finite compilation theorem and restore the whole framed input. Test the transposition on nonsquare matrices to expose a changed stride.

## Physical menus from comparison words

21 December 2026 · EQ-006 · 1689–1698 · [84e729cc](https://github.com/david-arruga/atl-lean-formalization/commit/84e729cc164f00ff9eea1a545a0a981c9c5e5d09) · [Physical menus from comparison words](coalition-refinement.md#physical-menus-from-comparison-words)

A proof on isolated rows admits free profile generation, implicit duplication and external row boundaries. Remove all three assumptions by reusing the dense menu generator, scanning the mask as a counter and routing each generated stream through two charged copy passes. Derive a separate output bound from the semantic count of replies, avoiding the cost of the scans in subsequent tape length estimates.

## Physical grouping of a row

21 December 2026 · EQ-006 · 1680–1688 · [72470a6f](https://github.com/david-arruga/atl-lean-formalization/commit/72470a6ff3eeb301bd3f329097e246251c0e78c6) · [Physical grouping of a row](coalition-refinement.md#physical-grouping-of-a-row)

A suffix of later destinations can begin with a legal unary field. Never search it for an end marker. Count the fields from the framed profiles and drop just that many. Charge the extra pass even on the last row. Distinguish the two input copies from a single tape referenced twice.

## Stable coalition grouping

21 December 2026 · EQ-006 · 1676–1679 · [0467a6a5](https://github.com/david-arruga/atl-lean-formalization/commit/0467a6a5aa0add4b97aa1b43c202c3fde1d940ef) · [Stable coalition grouping](coalition-refinement.md#stable-coalition-grouping)

A count of profiles or a permutation of the flattened table cannot establish which replies belong to a move. Prove a stable coordinate filter identity on dependent products. Then use an explicit interleaving to show how a wrong split changes one-step power. Keep the two filters independent of the physical implementation so they can serve as a reference during lowering.

## Unary state fields

21 December 2026 · EQ-006 · 1670–1675 · [b6339325](https://github.com/david-arruga/atl-lean-formalization/commit/b6339325e5116a3f192f212b463c72c08c6f2fe0) · [Unary state fields](coalition-refinement.md#unary-state-fields)

A polynomial bound on the number of transition addresses leaves binary decoding unpaid. Use the big-endian value theorem and a measured unary doubling loop. Leading zeros, consecutive zero destinations and a one-state system test width and termination conventions. Keep the table order until a separate proof establishes exactly which entries must be grouped.

## Initial matrix from raw input

21 December 2026 · EQ-006 · 1661–1669 · [3ca3206d](https://github.com/david-arruga/atl-lean-formalization/commit/3ca3206dec5936e7a1a58ddcf74b73778523d3ad) · [Initial matrix from raw input](coalition-refinement.md#initial-matrix-from-raw-input)

A proof per label pair does not justify a nested traversal. Count the moves between labels and the two different rewind loops. Require the exact program word to expose swapped indices and misplaced barriers, even when both games happen to have identical labels. Test the positive-domain assumption of the output-sensitive estimate separately from the unconditional exact formula.

## Parallel field preparation

21 December 2026 · EQ-006 · 1654–1660 · [5befa294](https://github.com/david-arruga/atl-lean-formalization/commit/5befa29420c98f74800dffb7fa20160b982a8efc) · [Parallel field preparation](coalition-refinement.md#parallel-field-preparation)

Feeding the earlier explicit reader with a functional tape decoder would silently reverse the validated output. Start from exactly the physical configuration delivered at a pass and move each bit on the tapes. The two games have unrelated sizes. Running them in parallel is sound because the work banks are disjoint, the mask stays idle and the first terminal bank cannot change while the other completes.

## Separating explicit rows

21 December 2026 · EQ-006 · 1649–1653 · [0ab0af7c](https://github.com/david-arruga/atl-lean-formalization/commit/0ab0af7c39b267336de9289b2631a871dd35f2a4) · [Separating explicit rows](coalition-refinement.md#separating-explicit-rows)

A scan that assumes each row has the same number of destinations would locate the second label incorrectly on nonuniform games. Compute the boundary from the encoded menu fields using the existing multiplication proof. Accumulating each kind of field on its own tape lets later stages use a fixed stride for labels without assuming a fixed stride for full rows.

## Restoring instruction writers

21 December 2026 · EQ-006 · 1646–1648 · [2f362e0d](https://github.com/david-arruga/atl-lean-formalization/commit/2f362e0d86e1105bd64581791f61d54b1955cee1) · [Restoring instruction writers](coalition-refinement.md#restoring-instruction-writers)

A compiler that receives an already computed address or a list of aligned labels could hide the cost of indexing. Derive the address from the actual pair enumeration, implement multiplication by repeated scans and require equality of the complete restored tape configuration. Treat field selection as a separate cost. Rectangular matrices expose a wrong stride and distinct trailing bits expose a writer that reads beyond the stated label width.

## Synchronous matrix execution

21 December 2026 · EQ-006 · 1634–1645 · [010aabc3](https://github.com/david-arruga/atl-lean-formalization/commit/010aabc35b552ea9892f6d83f7262e107eb6264f) · [Synchronous matrix execution](coalition-refinement.md#synchronous-matrix-execution)

A matrix operation can inspect arbitrarily many cells if the access model hides addresses or whole rows. Generate unary reads and use two separate buffers. Pay for every seek, restoration and barrier. A second risk is moving all computation into a compiler. Generate the same nested tests directly from the validated menus and labels, without computing the fixed point. Keep the missing physical writer explicit even after proving polynomial output length and a linear interpreter clock.

## Validation of both systems

21 December 2026 · EQ-006 · 1623–1633 · [7acf540f](https://github.com/david-arruga/atl-lean-formalization/commit/7acf540f99114a402368aac32e8d0d2877dd6279) · [Validation of both systems](coalition-refinement.md#validation-of-both-systems)

Use the physical translator already proved for REP-004. An invalid profile may occur only in the final row of the right-hand input. Prove an absorbing failure and a bound on all rows, even those skipped after a failure. The size estimate uses menu occurrences rather than the smaller weight available only after valid singleton checks. Decode just the three output tapes in the reference consumer so that an omitted signature, a changed start or a swapped mask cannot be rescued by access to the original instance.

## Physical comparison reader

21 December 2026 · EQ-006 · 1616–1622 · [cbb1d7aa](https://github.com/david-arruga/atl-lean-formalization/commit/cbb1d7aa42e3a8bd7911c35a2e0e9876126161bc) · [Physical comparison reader](coalition-refinement.md#physical-comparison-reader)

An abstract register machine could accidentally charge constant time for copying a whole count or clearing the input on rejection. Lower the parser to the existing binary bank, leave dead data untouched and prove the four intermediate tape phases cannot halt early. Keep the initialized machine distinct from a single-tape decision program.

## Comparison reader

21 December 2026 · EQ-006 · 1601–1615 · [c7965e44](https://github.com/david-arruga/atl-lean-formalization/commit/c7965e44019eee4f4a0c97b434d470856414ecfe) · [Comparison reader](coalition-refinement.md#comparison-reader)

A field attempt can hide a range comparison. Implement that comparison, reject a missing bit, and store the three exact byte-free fields separately so validation need not discover their boundaries again. The initial polynomial bound suffices for termination. A second proof charges pending work at every control state to avoid multiplying impossible worst cases. Neither successful parsing nor equality of the three stacks certifies validity of the listed games.

## Source determinacy

21 December 2026 · EQ-006 · 1595–1600 · [a6dabe22](https://github.com/david-arruga/atl-lean-formalization/commit/a6dabe228d220999af39c75f7f049c37c261af3d) · [Source determinacy](coalition-refinement.md#source-determinacy)

Ask which side, if any, must have a controller. Matching a fixed target move of the complement requires a single source move covering all replies. Failure of A to force the bad set upgrades to such a move precisely at a determined source. Turning only the target into a sequential choice fails. To distinguish sufficiency for one pair from necessity in general, vary both the valuation and the target. Restricting replies preserves identity matching and supplies the converse with one atom. This sharpens the fragment comparison while retaining the primary source’s concurrent setting.

## Positive next and dual operators

21 December 2026 · EQ-006 · 1589–1594 · [5d34d8c9](https://github.com/david-arruga/atl-lean-formalization/commit/5d34d8c98437ca3a0816969a90f412fb38c78fc2) · [Positive next and dual operators](coalition-refinement.md#positive-next-and-dual-operators)

Distinguish a negative literal from a negative strategic occurrence. A positive normal form can use a dual complementary next with a negative literal. Testing it on the earlier pair in reverse order shows that dropping all backward obligations changes the fragment. Keep the two masks independent and reuse the finite successor separator proof. Neither the simulation test nor the new characterization requires an extension to ATL star.

## Ordinary matching and growth

21 December 2026 · EQ-006 · 1583–1588 · [8dec23c1](https://github.com/david-arruga/atl-lean-formalization/commit/8dec23c18b2d84adf76d050bd487092f1078c284) · [Ordinary matching and growth](coalition-refinement.md#ordinary-matching-and-growth)

Separate two ways of varying the signature. One player already represents ordinary matching. The semantic embedding also has linear output length on typed inputs. Neither fact proves a resource-bounded mapping of languages. With unboundedly many players, even reduced menus with distinct supports can encode an exponential number of joint profiles. Use a valid self-comparison so that neither malformed data nor rejection explains the growth.

## Comparison words

21 December 2026 · EQ-006 · 1575–1582 · [1fcf0294](https://github.com/david-arruga/atl-lean-formalization/commit/1fcf0294c35892efdad73529f6a47397560bd37a) · [Comparison words](coalition-refinement.md#comparison-words)

Keep invalid words distinct from negative comparisons. Parse one common signature and test the cap before profile construction. A conditional bound on words already known to respect the cap would leave oversized decoded inputs untreated. Use the existing independent ATS proposal semantics for both verdicts. Normalization preserves each system’s classical theory and therefore the comparison, without preserving enumeration costs.

## Uniform signature obstructions

21 December 2026 · REP-004 · 1570–1574 · [10911735](https://github.com/david-arruga/atl-lean-formalization/commit/10911735c53763d9771f9c0e245007c2cad0fc79) · [Uniform signature obstructions](arrival-wire.md#uniform-signature-obstructions)

A construction-specific diagonal leaves open better encodings. Separate two universal questions. Label agreement at a single covered point gives a counting argument against every binary output decoder without access to the valuation. A one-state decoder attains the worst-case length on the family. For player arity, every normalized valid listed target must charge each player even after removing all redundant actions. Compression by a shared dictionary prevents transferring this latter argument directly to binary output. Keep REP-004 partial under the source encoding requirement.

## Materialized relation tests

21 December 2026 · EQ-006 · 1562–1569 · [e0fa142f](https://github.com/david-arruga/atl-lean-formalization/commit/e0fa142fe55930eeeb91d3c841d33bde7a2be632) · [Materialized relation tests](coalition-refinement.md#materialized-relation-tests)

Use one old matrix for both directions. Two separate simulations would accept the branching regression. One root can also choose a strictly weaker successor that can be simulated by the other root's only successor. That successor cannot match it in both directions. Count every reply pair in the instrumented evaluator to obtain a reproducible exact formula independent of short-circuiting in an optimized implementation.

## Deletion rounds

21 December 2026 · EQ-006 · 1559–1561 · [e38b1184](https://github.com/david-arruga/atl-lean-formalization/commit/e38b1184f75c610c165b50744fa84d4cb4433107) · [Deletion rounds](coalition-refinement.md#deletion-rounds)

Use separate forward and backward families in a single decreasing iteration. The all-coalition result in BisimulationDepth cannot determine what a singleton family retains. The fixed-coalition example distinguishes the two at the roots. AHKV98 page 4 explicitly fixes the agent set for complexity. This matters when deriving polynomial bounds from joint profiles.

## Relation testing after the two model translations

21 December 2026 · [Source check for EQ-006](model-representations.md#from-preservation-to-relation-testing)

AHKV98 Theorem 3 uses deletion of state pairs for a specified coalition. The existing all-coalition stopping theorem supplies a proof pattern, while the two-by-two example rules out silently adding the complement to the move test. Reuse the finite-layer argument on an enumeration of pairs. Separate the bound on rounds, the check within one round and both hardness reductions. This is a plan for the next block.

## Literal model translation

21 December 2026 · Blocks 1539–1558 · [Source comparison](arrival-wire.md#comparison-with-lmo08)

Remove the sharing assumption by materializing each row under a charged scan and rewind. Keep three degrees of input detail explicit. At fixed signature the table count suffices. For a supplied signature a coordinate charge suffices. For the compact input a syntactic activity hypothesis suffices. The diagonal without activity forces supercubic output for this construction, even when the query is removed. Inferring an unconditional result by absorbing a varying player or alphabet count into a constant would be unsound. Keep the source qualification visible and move to independent relation tests. Reopen the size question if stronger source evidence or a different translation resolves it.

## Reverse model machine

21 December 2026 · Blocks 1522–1538 · [Proof and hypotheses](listed-ats.md#reverse-model-machine)

Use the direct explicit table as the endpoint of LMO08 Theorem 4.2(4). The earlier instrumented reader need not be simulated. The new machine constructs the same typed game from the frame, so all physical costs belong to the run that witnesses the semantic result. Keep the occurrence bound even for valid inputs since validity does not imply a reduced presentation. For the other direction, check the cost of writing the literal listed model at fixed signature to remove reliance on a shared output convention.

## Physical intersection

21 December 2026 · Blocks 1511–1521 · [Resolver](listed-ats.md#physical-intersection)

Scanning all fixed-width codes lets terminal borrow restore the all-ones starting candidate. Checking membership independently of multiplicity is essential. The successful codes equal the intersection only because some proposal must witness each code. The zero-player test exposes the missing hypothesis. Reject rows with zero or multiple common states before trusting output.

## Generating all projections

21 December 2026 · Blocks 1500–1510 · [Profile generation](listed-ats.md#generating-all-projections)

The forward generator already produces the exact joint order. Copy only its dense length fields, then consume its length-prefixed records directly. Each unary unit pays for an actual increment. Reusing the generator avoids a second ordering argument. It does not import the forward polynomial bound since the reverse source omits the product table.

## Physical projection

21 December 2026 · Blocks 1491–1499 · [Tape selector](listed-ats.md#physical-projection)

A result list alone cannot certify that the requested menu position exists. Preserve a success bit and copy the native length field, including for an empty proposal. Restore the directory in one sweep per profile to avoid an implicit restart operation. Compare diagnostic walks by erasure. Their source counts do not pay for physical movement. The profile generator should supply the indices without a typed oracle.

## Model and word interfaces

21 December 2026 · Blocks 1472–1490 · [Forward translation](arrival-wire.md)

LMO08 compares models. A formula length hidden in a bit bound is avoidable. Run the same control above arbitrary untouched bits, prove both model codecs and use an ordinary input head plus 30 blank work tapes. The default atom used to instantiate existing semantic types never appears on either model tape. For arbitrary complete words reuse WordValidator and explicitly charge copying its restored input. The sixth-degree validator bound cannot be promoted to cubic by the model theorem. Shared output still requires a dictionary-aware reader. Move next to the reverse execution while preserving this convention in the final comparison.

## Model size and time

21 December 2026 · Blocks 1461–1471 · [Forward translation](arrival-wire.md)

Cubing the binary input bound would charge identifier widths three times and include the formula. Instead bound menu sums by k plus the product, count the raw rows once and cancel the suffix in the output. A one-state game with one player exposes the unary schedule even for a fixed signature. Its m profiles have payload m(m+1)/2, scanned m times. This separates the q²m estimate for this code. It gives no lower bound for all possible translations.

## The complete validated run

21 December 2026 · Blocks 1448–1460 · [Forward translation](arrival-wire.md)

A sum of first halts can conceal uncharged setup and storage moves. Assign temporary roles to the directory core during preparation. Write the prefix directly to the reference tape and invoke the directory with a nonempty accumulator. Two reverse transfers onto the untouched query suffice. The guard is outside the physical interval. Malformed input must not run this unchecked product loop.

## Reading and writing the prefix

21 December 2026 · Blocks 1436–1447 · [Forward translation](arrival-wire.md)

The destination field in the input has the source width. The output point uses the larger carrier, but identity references still address the source dictionary. Preserve the point until the count is available. Extend it on the left and restore the target width. Consume a separate copy of the source width to initialize the identity counter. Test the final state as point so a dropped nonzero bit is visible.

## Widths and addresses

21 December 2026 · Blocks 1425–1435 · [Forward translation](arrival-wire.md)

A power of two separates the width of n from the field width for n states. Skip one unary mark before the first increment and retain the singleton minimum of one bit. Preserve the count and emit a zero buffer of the same width. For the first hit, increment that padded buffer q times. This counter represents q within q+m because each original state has a profile.

## Counting and restoring rows

21 December 2026 · Blocks 1414–1424 · [Forward translation](arrival-wire.md)

The previous writer established the row execution after the caller had sliced the whole input to count the profiles. Reuse the same unary multiplier with initial product one. Count completed fields irrespective of the state they name, and remember every consumed bit to restore the suffix. This avoids charging a product for an invalid input. Validation must precede the pass. It remains a separate time obligation.

## Continuous directory execution

21 December 2026 · Blocks 1399–1413 · [Forward translation](arrival-wire.md)

A list of pre-cut rows hides the cost of finding the next row. Use the original state width as a unary seed. Multiply by each positive menu size while reversing the menu. Every intermediate product fits the destination segment. Copy exactly that many bits and enter the existing row control after its label and reversal prefix. The distinct width of target addresses remains fixed while the register advances. The time bound covers one continuous passage over the rows. The caller still computes capacity via Slices.parse, so verification of the full translation time must include a preparation pass and the output join. The diagonal is a lower bound for this implementation only.

## Integrated row execution

21 December 2026 · Blocks 1384–1398 · [Forward translation](arrival-wire.md)

Separate first halts can hide copying between routines. Use fixed wiring for top-symbol observations and single-stack commands only. Keep the menu copy, binary register, unary width, label input and growing output in five dedicated positions. Explicitly duplicate the menu and erase the spent cache. Check failure one step below the common budget, including a failure in the last row.

## Binary tag construction

21 December 2026 · Blocks 1374–1383 · [Forward translation](arrival-wire.md)

A fixed-width register that wraps at the last record can accidentally pass an output-only test. Require the final value too, allowing growth only once the exclusive endpoint is reached. The driver uses the slice parser to avoid invoking high-level profile enumeration before the machine. Products for locating the destination slices and determining capacity still need an implementation. Keep these costs outside the three calls.

## Unary profile generation

21 December 2026 · Blocks 1364–1373 · [Forward translation](arrival-wire.md)

Equal final cache lengths can hide unequal costs. For a single active player, placing that player last multiplies all later suffix copies. Exercise both orders and charge each intermediate layer. Every positive menu admits at least one action, so the new layer covers the erasure of the previous one. Keep the singleton empty profile at the base, even though external game signatures are positive.

## Binary stacks and tapes

21 December 2026 · Blocks 1351–1363 · [Forward translation](arrival-wire.md)

A transition on natural numbers can accidentally hide unbounded arithmetic. Restrict its implementation to the visible top of each of fifteen binary stacks. A first tape tick either pops or moves to a fresh position and the second commits a pending push. Require blank scratch and equality of the whole represented tape. The batch theorem keeps the input setup and output handoff outside each invocation explicit. This is a separate multitape implementation of one component. No degree-preserving simulation on the one-tape decision model is assumed.

## Menu execution

21 December 2026 · Blocks 1339–1350 · [Forward translation](arrival-wire.md)

Completion of one scan does not price the loop that constructs the next proposal or prepends a length to a list of hits. Reuse the unary menu stream, store the reversed tags and their count, and flush both before the next scan. Separate a computable simulation limit from the first completion time. The old traversal charge bounds the new times in both directions. The cubic lower bound survives early stopping.

## Restoring scan

21 December 2026 · Blocks 1332–1338 · [Forward translation](arrival-wire.md)

Tape.scan specifies a sequential read but a fresh call starts at the old list head for free. Replace this restart by a return over every visited bit. Use a split word for the cache and unary stacks for the indices. The spent marks give a reset budget even when the requested index is arbitrarily large. A first-completion theorem allows a calling control to detect the end without access to a precomputed run length.

## Prepared translation

21 December 2026 · Blocks 1324–1331 · [Forward translation](arrival-wire.md)

A final payload charge misses the intermediate suffix layers. Reuse the profiles that determine the slice boundaries in the dictionary and charge all layers even under full copying. For this scan order every proposal crosses every framed profile, giving a matching cubic family. This makes an extra logarithmic charge per visited bit unsafe for the desired degree. Concentrate the next proof on actual movement and restoration. GJ04 Proposition 16 supplies the semantic precedent for retaining the original locations. Its construction imposes no particular binary layout.

## Serialized row cache

21 December 2026 · Blocks 1313–1323 · [Forward translation](arrival-wire.md)

Global inactivity need not be assumed away. Even when the signature varies, a player who has two actions somewhere can be counted against menu growth. This hypothesis is about choices, including redundant ones. Keep it separate from observability and from the unrestricted shared writer. The shared writer now generates the next address once per profile. Its last increment can grow the temporary register beyond the output width. Charge that increment and each traversal past a nonmatching profile.

## Validated slices

21 December 2026 · Blocks 1300–1312 · [Forward translation](arrival-wire.md)

Treating an action coordinate or a decoded successor as a unit operation would hide the access cost. Reuse the canonical enumeration and its existing list traversal. Each listed action index fits in unary within the corresponding positive menu count. The hit references are exactly the validated transition fields. Preserve their order and the formula suffix directly. Validate before taking any slices.

## Share the forward rows and test the cost of expansion

21 December 2026 · Blocks 1287–1299 · [Forward ATS translation](arrival-wire.md)

LMO08 §2.1 leaves the unit of table size underspecified for variable arity. Test the one-entry interpretation with singleton menus. Next fix one player and vary the number of moves to separate the displayed construction on p. 20 from its more specific cost estimate. Finally vary both parameters together to test the binary writer. The width factor alone defeats a uniform cubic bound for the expanded word.

Retain that word as the semantic reference and as input to the existing checker. A separate dictionary reuses whole rows, including labels. Require exact recovery of the original listed value and charge every reference. The mixed-radix position proof permits a consecutive counter instead of a search per identifier. Keep machine execution open and specify the representation in every comparison.

## Separate move sets from their indexed presentations

20 December 2026 · Blocks 1280–1286 · [Extensional ATS size](listed-ats.md#extensional-ats-size)

LMO08 Definition 2.3 counts distinct states inside each move and distinct moves inside each state-player menu. The wire compiler preserves indexed choices, including repeated ones. Keep that contract. Provide a separate normalization and prove alternating bisimulation on equal states. Normalization can reduce the number of emitted profiles even when all labels and successors agree. State the bounds for reduced presentations, charge labels and the query separately, and retain the original length for any preprocessing of unrestricted input.

## Select a proposal by the outgoing borrow

20 December 2026 · Blocks 1273–1279 · [Proposal selection](listed-ats.md#proposal-selection)

The action cursor supplies an index. A list implementation still has to reach the selected cell. Reuse the binary predecessor and detect zero through its borrow flag, including the final scan of zero digits. Count initialization even on an exhausted menu. Keep the existing inspection count so selection composes with the state comparison proof. Reverse action indices in the proof to account for the distribution of positions across the complete product without changing the order of emitted successors.

## Charge state equality by fields and by total payload

20 December 2026 · Blocks 1267–1272 · [Comparison accounting](listed-ats.md#state-identifier-comparisons)

A membership scan visits a cell even when its suffix already contains the target. Preserve that inspection and skip the redundant equality test. For each comparison, reserve both fields and count paired digits through the first mismatch. This keeps the report and ordered requests intact. Summing the selected membership lengths row by row bounds their weighted total by the input payload per profile layer. Validity supplies a sharper profile bound that would fail for arbitrary collections of empty proposals.

The [remaining obligations](listed-ats.md#remaining-proof-obligations) specify the stopping point for REP-004. For the exponential direction, a proved polynomial simulation overhead can absorb representation costs. Preserve the degree in the cubic direction.

## Share a menu size across two consumers

19 December 2026 · Blocks 1259–1266 · [Shared menu cursor](listed-ats.md#shared-menu-cursor)

A single logical size lookup can traverse several nested projections. Passing the player index explicitly exposes each read. Retaining the size across the recursive call lets the generator prepend ordered action blocks and the writer prepend the unary field. The old vector path remains available for comparison. Replace its storage and alternative-list allowances to avoid charging both implementations. Keep digit visits separate from any claim about native execution time.

## Consume each joint action in player order

19 December 2026 · Blocks 1251–1258 · [Profile representation](listed-ats.md#explicit-profile-traversal)

A generated function describes the correct action but gives no primitive cost for evaluating it. The explicit list permits two measured implementations. Restarting each lookup incurs quadratic visits even with one possible profile. The selector already visits players in order, so it can forward the remaining tail. Keep the dependent function as the specification. The cursor proof preserves complete request logs, including late failures. Radix access during generation and action access during selection are separate operations.

## Trace the requests that produce each report

19 December 2026 · Blocks 1241–1250 · [Compiler lookup schedules](listed-ats.md#compiler-lookup-schedules)

Directory.with_requests takes a list supplied by the caller. Generate this list during selection, report preparation and row traversal. Retain the full trace even when a profile fails its intersection test. The buffered schedule illustrates why a smaller flat bill alone cannot establish a smaller total reservation. Charge its local vector reads as well, and keep both modes available. Neither the trace nor its erasure theorem specifies native memory traffic.

## Store the menu base with each state

19 December 2026 · Blocks 1232–1240 · [Directory access](listed-ats.md#directory-access)

The parser completes each menu directory before the outer state directory. Preserve that order in the nested writer. The separate flat view places menu blocks first and stores each base with its state. This makes the addressing operations explicit and permits an independent comparison with the nested representation. Charge the second image as an additional construction. Reserve enough address bits for the one-past cursor and reject a bad column before it can cross a row boundary. A per-request bound still needs a proof of which requests the compiler issues.

## Retain the previous binary counter

19 December 2026 · Blocks 1224–1231 · [Unary header preparation](listed-ats.md#unary-header-preparation)

The final increment gives the domain size and its input gives the largest legal index. A one-bit minimum handles size one. This construction removes repeated preparation from the state and atom readers. The potential given by the number of set bits pays for long carry chains. Keep the extra natural successor for dependent types visible and reserve digit work for it. Very short inputs may still cost more under the new reservation.

## Compare with the largest legal index

19 December 2026 · Blocks 1216–1223 · [Index arithmetic](listed-ats.md#index-arithmetic)

At powers of two the domain size needs one more bit than its indices. Compare with the inclusive bound q−1 and handle zero explicitly. Reuse the low-end comparison lemma in IndexOrder. Keep the existing typed result for the compiler and check the arithmetic independently on lists of digits. A shift that takes one step in a natural-number expression may traverse a whole register. The digit reservation makes that distinction visible. The binary domain required by the explicit decrement still has to be prepared.

## Separate retention from construction

18 December 2026 · Blocks 1210–1215 · [Local reader work](listed-ats.md#local-reader-work)

Pull.many reads the tail before constructing a list cell. A late failure can therefore retain many heads and produce no cells for that list. Track both events. Pull.cut similarly constructs the copied prefix only on success. A complete invalid code still incurs local decoding. Keep source extraction, copy construction, traversal of the copy and completed directory entries distinct. The counters describe source operations without assumptions about compiler optimizations.

## Charge completed directories before query validation

18 December 2026 · Blocks 1203–1209 · [Source traversal](listed-ats.md#source-traversal)

A bad last row may discard already packed menu directories. An invalid query discards all directories. The refined meter records both cases and replaces the previous directory term to prevent counting accepted input twice. Its two new units are extracted source bits and packed slots. Partial staging lists remain a separate cost.

The previous field attempt count cannot distinguish a bounded mask scan from a full suffix length check. The nested G family witnesses quadratic guard traversal. Pull.compile uses bounded mask reads and proves erasure to the earlier checker. The old entry point stays available as a reference. No machine-time claim follows from replacing the guard alone.

## Distinguish profile preservation from ATL equivalence

18 December 2026 · Blocks 1195–1202 · [Binary source and growth](listed-ats.md#binary-source)

Retain menu order and duplicates so the compiler has a precise input size and preserves profile indices. This choice can force exponentially many destination fields even when all profiles agree. The one-state comparison proves why an output lower bound for this implementation does not settle the cost of arbitrary semantics-preserving translations. Continue to report counted events separately from machine steps.

## Compute the ATS intersection before applying the CGS checker

18 December 2026 · Blocks 1190–1194 · [Compiler contract](listed-ats.md)

IndexedATS has a resolver as part of its data. A runtime estimate that treats that field as a primitive would hide the intersection. Give the compiler listed proposals and check the intersection of each joint profile by inspecting every candidate state. Test singleton cardinality on the distinct candidate list so duplicates within a proposal cannot affect semantics. Use a separate bound involving the number of menu positions for invalid inputs. Restrict the smaller membership-based bound to valid inputs. Keep the counted operations visible until there is an execution model for the remaining work.

## Count successor states separately from joint profiles

18 December 2026 · Blocks 1186–1189 · [Independent choices](satisfiability-upper-bounds.md#sharp-bounds-for-independent-choices)

Read each bit back from the target valuation. This proves injectivity for the chosen witnesses without assuming transition injectivity for arbitrary games. The label argument also explains why merging just two destinations can invalidate a guarantee. A root may be one of its own successors. Reuse that state to attain the size bound and let every other state have one legal profile to minimize the total entry count. Use the existing dense-mask grammar and encoder to charge the formula, keeping the three measures distinct.

## Separate the long-run objectives on finite graphs

18 December 2026 · Blocks 1180–1185 · [Recurrence and persistence](recurrence.md)

LMO08 §4.2.2 appeals to CTL non-definability. Supply the missing finite argument directly with levels, quiet states and pulses. The self-loop and successor closure at quiet states reduce safety and strong until to bounded tests there. Pulses have a unique successor. Preserve paths when numbering the graph and reverse the labels for persistence so both counterexamples use the positive atom. Check the opposite polarities by attaching a new continuation to a finite prefix.

## Test dependencies along each binder path

18 December 2026 · Blocks 1176–1179 · [Alternation-free AMC](amc.md)

Use positive normal form so that variable occurrences are monotone by construction. A de Bruijn index identifies the binder even inside a repeated binder kind. Entering a binder deletes access to older variables of the opposite kind. Every translated operand is closed, so a nested independent binder is harmless. The checked dual complements free valuations as well as flipping constructors. For strictness, reuse the existing finite release separation and expose the table size in the public theorem.

## Separate exact local representation from ATL validity

18 December 2026 · Blocks 1171–1175 · [Effectivity](effectivity.md)

Use the complete minimal core of the empty coalition as the definition of true playability. Prove its equivalence with a principal filter and with the singleton test for the grand coalition. A local game provides exactly the actual outcomes as generator. In the converse, reuse MoveTable.reply with zero positive digits so that one outsider can choose any admissible outcome while the coalition's ballots remain fixed. Keep the action types unrestricted.

Abstract validity takes a different route. Localize both induction principles using the empty-coalition invariant itself. This avoids inferring a least successor set on infinite carriers. The cofinite regression checks why that distinction matters. The validity theorem concerns individual formulas with the signature assumptions of finite completeness.

## Keep the family of coalitions explicit

18 December 2026 · Blocks 1166–1170 · [Representation comparison](model-representations.md)

A response to each column after matching a row does not determine a column chosen before the row. Use a forward and a backward family of allowed modalities and swap them under negation. The positive converse separates a failure of theory inclusion without negating a strategic subformula. The two-way converse reuses the Boolean separator for a single chosen coalition. Image finiteness enters the converse proofs only.

Index ATS proposals by local choices, allowing duplicate indices. Prove a proposal has the required successor through an actual complementary response. Give every original state a start copy so that states without predecessors are represented. Count list memberships before making any claim about writing the encoding.

## Decide column membership before changing any widths

The tight problem depends on the union of the players named throughout the formula. Separate projections of sibling subtrees could merge distinct players. [ExactCode.tree](../ATL/Complexity/ExactCode.lean) uses one ordered list throughout. The existing [validator and indexer](../ATL/Complexity/SATPrepare.lean) also protect against a malformed input becoming well formed through deletion.

The machine leaves the original field positions intact while computing support. A mark records each temporary selection. The return pass applies the global decision. Only the final packing pass shifts data. This lets the proof reuse the original constructor marks across every column and gives a [quadratic compression bound](machine-choice.md#tight-satisfiability) after indexing.

## Insert the absent bit before reading a mask

The general signature may have width zero, but the existing counting reader expects a positive width. Adding a one to the unary header and inserting a zero at the front of each mask gives the reader exactly the width it expects. [FreshMask](../ATL/Complexity/FreshMask.lean) proves the correspondence even for short input. The atom field retains its original width.

The conversion scans tokens without a pending-child counter. [Forest reflection](../ATL/Complexity/FreshCode.lean) justifies leaving the tree check to the supplied solver. This avoids an additional validation pass. For the tight problem, a column can be removed only if it is absent throughout the formula. Its support calculation therefore needs information from the entire stream.

## Place the validity complement after validation

Validity and satisfiability both reject malformed input. Flipping the entire decision machine would change the verdict on those words. [ValidUnsat](../ATL/Complexity/ValidUnsat.lean) preserves the builder and flips only the successful continuation. [The inverse syntax lemma](../ATL/Complexity/ValidSyntax.lean) permits insertion before full validation. For hardness the complemented source produces a canonical output, so the writer inserts the three bits once and needs no fallback.

## Distinguish the two roles of an unnamed player

A formula using only the empty coalition can already witness general hardness on a one-player carrier. Under the tight convention its support would give zero players, excluded by the reference semantics. [A false disjunct](../ATL/Complexity/TightPad.lean) names one player and preserves the formula at every state. The [writer](../ATL/Complexity/TightWriter.lean) uses an existing atom to keep the atom header unchanged. Neither construction estimates the cost of extracting the support of an arbitrary input.

## Fix the carrier while preserving empty support

One-player hardness alone leaves larger fixed signatures open. The [expanded fragment](../ATL/Complexity/HardFragment.lean) uses universal next and always. Empty support lets [the semantic transfer](../ATL/Complexity/FixedMask.lean) reuse the strict-extension theorem at every positive width. This also explains the restriction to positive player counts.

Reusing the supplied decision machine requires a charged header guard. Reusing the reduction requires changing the header and every coalition field. [The writer](machine-choice.md#fixed-player-satisfiability) keeps the eight work slots and changes only the relevant output routines. The tight reduction above supplies a separate naming clause.

## Reuse the two counters across the full word

The [initial-row writer](../ATL/Complexity/HardSeedMachine.lean) leaves the outer index intact and shifts a temporary copy. Its address test includes every leading zero and ends with both loop counters restored. This permits a second pass for the default clause. The final blank has the head annotation exactly when the input is empty.

The [temporal writer](../ATL/Complexity/HardTemporal.lean) reuses the same slots. The inner bound is the outer bit index, which may be zero. A test before entering the loop handles that case. The exact tape restoration lemmas let the final composition inherit the allocation boundary. The [classification](machine-choice.md#complete-supplied-sat-reduction) uses configuration counting on the resulting total transducer.

## Keep padding and loop limits on the tape

The first clock atom has identifier zero, so a significant-digit scan alone would print no index bits. [HardAtomMarker](../ATL/Complexity/HardAtomMarker.lean) computes a marker from the predecessor of the atom count. The scanner discards this high bit and emits every lower bit, including leading zeros. [HardAtomBank](../ATL/Complexity/HardAtomBank.lean) proves that the arithmetic preserves both sources.

A bound on space up to a constant factor cannot establish that the next register is blank. The header proofs now retain the supplied space limit. [HardPayloadStart](../ATL/Complexity/HardPayloadStart.lean) instantiates it with the precise boundary and uses [RootComplete.allocateAt](../ATL/Complexity/RootComplete.lean) to allocate a fresh marker. The previous five-slot allocation theorem remains available as a specialization.

## Separate the order of emission from the tape implementation

[HardPrefix.Writes](../ATL/Complexity/HardPrefix.lean) quantifies over the initial consumer state and a trailing word. This allows a prefix emitter to be composed with an arbitrary next clause. The order matters because the wire format associates Boolean folds to the right. [HardLoop](../ATL/Complexity/HardLoop.lean) prints the beginning of each conjunction during an increasing scan and terminates with one tautology. [HardEmitSeed](../ATL/Complexity/HardEmitSeed.lean) consumes the input in order and processes one final blank. The blank receives the initial control when the input is empty.

[The header machine](machine-choice.md#streaming-the-reduction) uses the polynomial power before rounding. This keeps both the input length plus two and its power available. Consuming the temporary sum restores the power bank exactly, allowing later routines to reuse those values.

## Fix the target word before building the writer

[HardWord](../ATL/Complexity/HardWord.lean) packages the finite serial translation as an ordinary supplied-signature input. One player suffices for the existing CTL embedding. This fixes both headers, the atom width, the mask at every modality and the parser's end-of-word condition. The output has a [polynomial length bound](machine-choice.md#binary-output-length) without any assumption about the writer.

Each machine transition emits at most one bit. [HardWriter.necessary](../ATL/Complexity/HardWriter.lean) therefore derives a length bound from a clock. A short word can still take a long time to produce. A sufficient next result is a logarithmic-space writer for this exact word, since the existing configuration count bounds its first halt.

## Share cell claims by time, address and incoming tag

A proof tree can duplicate the same earlier cell many times. [HardGraph](../ATL/Complexity/HardGraph.lean) uses a finite product of clock values, circular positions and three tags. Each time-zero vertex loops to itself, including when the input is empty. A positive-time vertex points to the three tagged predecessors. Sharing is sound because the deterministic run fixes a cell independently of the path used to reach it.

[HardSound](../ATL/Complexity/HardSound.lean) allows additional successors and does not assume tag uniqueness. AX constrains every matching successor. Each existential requirement sits inside the same producing triple. The decreasing time field justifies induction on a graph that may contain cycles. The writer must emit these constraints without traversing the witness graph.

## Recompute witness tables at the requesting row

The reference elimination algorithm shares a table across requests. The [binary machine](../ATL/Complexity/SATFullDecision.lean) checks every relevant temporal occurrence at the current live row. It can discard the table after reading one bit. This trades more scans for a fixed workspace layout. The [per-query bound](../ATL/Complexity/SATLayerClock.lean), [source sweep](../ATL/Complexity/SATFullSweep.lean) and [pruning clock](../ATL/Complexity/SATPruneBound.lean) charge those repetitions explicitly.

Elimination can only remove rows. Witness layers can add a previously false bit. [SATLayerWrite](../ATL/Complexity/SATLayerWrite.lean) preserves the old witness bit while writing a fresh answer. [SATLayerVisit](../ATL/Complexity/SATLayerVisit.lean) checks original liveness. After the last subset, the reverse pass restores the original bank and installs the new witness vector. This keeps first goal propagation possible and prevents a pending cycle from justifying itself.

## The continuation can move during deduplication

For a temporal occurrence under an explicit X with the same coalition, the generated request can coincide with the outer X. The physical guard requires the address of the retained copy. [SATDirectionCompare](../ATL/Complexity/SATDirectionCompare.lean) pins the temporal source and compares its generated step with either kind of retained request. [SATDirectionLocate](../ATL/Complexity/SATDirectionLocate.lean) proves that a failed comparison decreases the remaining rank while the target remains in range. The marker is installed once per cell and survives profile carries.

[The typed-row rule](../ATL/Complexity/SATDirectionRule.lean) derives the pending continuation from a present claim and an absent goal. For negated always, the stopping condition is the complement of the invariant, including when the invariant already starts with negation. The controller reads the two labels and runs the universal test. It skips a child search for an untriggered profile and can exit enumeration on the first failed implication.

## Keep parent liveness independent of witness height

At height one, only goal rows can enter the witness table. At height two, a pending parent can use a goal child even though the parent had a false bit at height one. Requiring a true parent bit in the restricted bank would prevent this first propagation. [SATWitnessScan.call](../ATL/Complexity/SATWitnessScan.lean) takes the parent from the original live bank and checks child membership in the scattered previous layer. A true child bit implies original liveness, so the existing typing proof applies.

[The pending-row proof](../ATL/Complexity/SATWitnessPending.lean) supplies a retained continuation from the closure. A positive reach direction can assign the target to every voter. An escape direction uses a refuting profile for a proper coalition. For the grand coalition every profile meets the negative condition. This justifies a universal implication scan without a second search for nonemptiness on typed pending rows.

## Preserve the profile across the child scan

A profile is needed again after each matching attempt. Erasing its digits during a guard call would invalidate the counter step on return. [SATAdapterBridge](../ATL/Complexity/SATAdapterBridge.lean) represents the profile workspace and the initial digit strip in the same symbol. The guard sees its own writable fields. The original workspace remains available when the guard finishes. [SATAdapterCodec.call](../ATL/Complexity/SATAdapterCodec.lean) preserves the transition count because it changes how a single cell is read and written in finite control. The physical scans for ranks and coalition membership are charged separately.

Zero retained slots leave no rank to read. A live parent supplies the nonempty bank required by the zero-slot specification. This argument depends on liveness. For a pending eventuality, the direction set must itself be nonempty and every required successor must belong to the previous witness layer. An arbitrary live row cannot discharge that obligation.

## The first outsider determines the negative target

The direct signed search can include several outsiders voting for different negative targets. Comparing every outsider with the same target would reject profiles accepted by the signed rule. [SATGuardRule.first](../ATL/Complexity/SATGuardRule.lean) identifies the first nonmember in player order. A separate complete scan compares the low-vote mask with the coalition. The designated outsider determines the target only when those masks agree. Grand coalitions always meet the negative guard.

The [size controller](../ATL/Complexity/SATSizePrepare.lean) counts retained slots after duplicate removal. Its two arguments are the player count and twice the retained count. The [guard layout](../ATL/Complexity/SATDigitLayout.lean) additionally needs the retained count itself and the current rank. Keeping these contracts explicit exposes the remaining conversion cost.

## Why direct signed votes suffice for universal search

The legal arena uses a collective residue to select negative votes. Computing that residue on tape would require extra arithmetic. [SATProfileCover.legal](../ATL/Complexity/SATProfileCover.lean) proves that each abstract signed profile has a legal profile preserving every low vote and every negative match. If there is a refutation, its coalition equals the set of low voters. Any other refutation must have the same coalition and hence the same target. Fix its members’ low digits and use the existing blocking reply for outsiders. Without a refutation, simply keep the low votes. Grand-coalition negative obligations hold in either case.

A witness for the covering profile satisfies the original requirements. Conversely every legal profile is signed. Thus universal quantification over signed profiles is exact, even for arbitrary candidate rows. [SATProfileDirect.onto](../ATL/Complexity/SATProfileDirect.lean) encodes every signed profile in the same radix used by the legal arena. The direct interpretation of a particular digit vector need not agree with its legal interpretation. Use this equivalence only at the universal next test. Eventuality paths may depend on particular choices and need a separate argument.

## Removing the slot ceiling

The bounded controller compiled one matrix per size. Replacing those matrices requires both indices to survive changes to the candidate child. [SATMatrixTape](../ATL/Complexity/SATMatrixTape.lean) uses two saved workspaces on the same head. Their default content comes from the working pair. The overlay re-encodes the saved symbols when the working child changes. The proof of restoration therefore includes the physical representation.

The [positive and negative queries](../ATL/Complexity/SATMatrixLogic.lean) select different workspaces. Reversing the pair can change the answer. The [universal loop](../ATL/Complexity/SATMatrixAll.lean) probes for the next index and releases its pin on exhaustion or early failure. Nesting two copies costs two factors polynomial in the input length. This removes the ceiling without changing the hypothesis of [SATCommonPairs.all_pairs](../ATL/Complexity/SATCommonPairs.lean). Arbitrary coalitions can require different combinations of obligations.

## Comparing every coalition with the last one

Two proper coalitions may differ in one bit. [SATLastSlot](../ATL/Complexity/SATLastSlot.lean) searches the parent from the payload end while the child retains the original address, player target and zero counter. The [offset walk](../ATL/Complexity/SATLastBit.lean) starts at the last slot and returns to the original address. This also handles a slot compared with itself. Agreement with a single reference implies pairwise equality by transitivity. For zero slots equality is vacuous, so the structural test checks existence separately.

[Bounded dispatch](../ATL/Complexity/SATBoundedPairs.lean) reuses the already verified fixed matrices. Every candidate count incurs a test and only a matching count incurs a matrix run. A ceiling of one blocks a two-slot row even when its semantic next test succeeds. Consequently the binary decision theorem explicitly requires the size bound. A single uniform decision still needs to retain two variable indices during child scans.

## Sharing a register between slots and players

A fixed comparison constant made the program depend on the requested slot. The [register comparison](../ATL/Complexity/SATRegisterEqual.lean) instead marks the target position on tape. Independent flags let a target, a running count and return addresses occupy the same cell. The remaining rank bounds further increments, so no valid run can overflow the available counter space.

At a slot, its address determines its rank. The [visitor](../ATL/Complexity/SATRegisterVisit.lean) can therefore erase the rank, lend the register to a player loop and recover the rank afterwards. This suffices for properties of one coalition at a time. For two players, the singleton masks 10 and 01 both pass the [proper coalition test](../ATL/Complexity/SATRegisterTeams.lean). They cannot justify the shared-coalition pair reduction. Comparing masks requires carrying information across visits.

## Slot numbering across two passes

The match visitor checks explicit requests and generated requests in different passes. Numbering requests in visit order could reverse the intended assignment of votes. For example, a G occurrence may generate a continuation before a nested explicit X. Conversely, an explicit X whose body is G can coincide with that continuation. [The order proof](../ATL/Complexity/SATRankOrder.lean) filters the retained table in source order. No address contributes two slots. [The predecessor machine](../ATL/Complexity/SATRankPrevious.lean) recognizes either kind on each earlier mark.

## Why ordered pairs suffice for one shared coalition

A member of the common coalition cannot vote positively for two different slots. An outsider prevents the grand-coalition exception, so a negative guard can hold only for the unique slot selected by refutation. For every choice of a positive slot and a negative slot, the blocking reply to the members' unanimous positive move realizes both. Profiles with a missing guard impose weaker conditions. [The equivalence](../ATL/Complexity/SATCommonPairs.lean) permits a different child for every pair, including pairs with equal indices.

The [negative controls](../checks/SATRank.lean) use two nested X requests and children where exactly one of the two bodies holds. Empty or disjoint coalitions can activate both positive demands together. Grand coalitions can activate both negative demands together. In each example, testing the pairs separately misses the simultaneous requirement and accepts a family that fails the original profile test.

## Why one slot can use constant guards

Choose the sole positive request for each member of its coalition. The [blocking reply](../ATL/Satisfiability/OneStepGame.lean) preserves those choices and makes the negative condition hold. This includes the grand coalition, where the negative condition holds automatically. Both guards are therefore true under one legal profile. A child meeting both implications meets every weaker combination. Conversely, universal profile success includes this particular profile. [SATSingleVote.equivalent](../ATL/Complexity/SATSingleVote.lean) proves both directions, including empty child lists.

With several slots, the individual replies need not be compatible. For example, a player belonging to two coalitions cannot simultaneously cast two different positive votes. The general visitor therefore takes separate guard procedures. Their contract uses the original slot index even though explicit and generated requests are visited in separate reverse sweeps.

## Why the visitor reads only two labels

The [typed agreement theorem](../ATL/Complexity/SATSlotRule.lean) uses local consistency in both rows. It obtains the negative parent label by complementing the positive next label, and the opposite child label by complementing the body label. If the body is a negation, its opposite is its operand. This avoids looking up a double negation that might be absent from the closure. Reachability of the pruning vector supplies both typing facts. For arbitrary rows use the earlier [encoded test](../ATL/Complexity/SATVoteMatch.lean), which checks the negative labels directly.

## One sweep with two different return passes

The child and parent sweeps share a cursor and counter. The parent sweep must commit new decisions. A nested child sweep must restore the old vector. [SATPairRound](../ATL/Complexity/SATPairRound.lean) selects the commit pass after the shared sweep and exchanges the roles of the tracks at the boundary of each live-row call.

[Transposition](../ATL/Complexity/SATPairLayout.lean) fixes symbols outside the image of the product encoding. Swapping the two decoded components without checking that the symbol is canonical could collapse distinct temporary symbols. The involution proof covers every symbol, so the visitor may use arbitrary scratch values as long as it restores the tape.

The [concrete fragment](../ATL/Complexity/SATPairFragment.lean) deliberately runs child searches even though the live parent already guarantees existence in this case. This gives a direct check of nested execution from binary words. It makes no claim of an efficient propositional decision procedure.

## Why child scans roll back

A parent may already have rejected the first row in its pending output. That first row can still be the only matching child of a later parent. The [overlay](../ATL/Complexity/SATChildView.lean) presents the old component of every bank cell to a second mask counter. It uses the descriptor capacity to distinguish membership chunks from bank data. This matters because the same work symbols encode both kinds of information.

A match temporarily clears the corresponding live bit on the child track. Continuing through overflow resets the mask. The [return pass](../ATL/Complexity/SATChildRestore.lean) records any difference and reinstalls the old bits. Keeping the changed bits as in an outer pruning round would leave information on scratch. Restoring the virtual initial state makes the auxiliary track physically blank again.

The [paired controller](../ATL/Complexity/SATPairDecision.lean) uses the enlarged alphabet throughout. The original controller and its clock remain available.

## Two orders in successor search

The [register](../ATL/Complexity/SATVoteOrder.lean) visits big-endian bit strings in increasing numerical order. Player zero controls the least significant digit of the resulting profile index. With two players and one slot, index 1 gives digits (1, 0) and index 3 gives (0, 1). Reversing the player order could preserve an exhaustive Boolean result while changing which coalition votes for which request. The [digit theorem](../ATL/Complexity/SATVoteDigits.lean) checks agreement at every index.

A parent may refer to a negative next formula whose body starts with negation. The [encoded operation](../ATL/Complexity/SATVoteSlots.lean) removes that leading tag and otherwise adds one. Always adding a tag could ask for a formula absent from the closure. The [matching theorem](../ATL/Complexity/SATVoteMatch.lean) holds on arbitrary rows, even before local consistency is established.

## Why a round keeps two versions

A pruning round tests every live row against the same candidate family. For example, with slots 0 and 2 live, deleting slot 0 must leave it available as a potential child while checking slot 2. A processed cell therefore holds both bits until the final reverse pass. [SATSnapshot.snapshot](../ATL/Complexity/SATSnapshot.lean) recovers the old bit independently of the proposed prefix. The boundary between processed and unprocessed cells identifies the current mask.

[Rank](../ATL/Complexity/SATScatter.lean) counts earlier live bits. Slot 2 in the example has dense index 1. Decisions are scattered back into the original slots, consuming no answer for a dead slot. This retains list order even for repeated labels. [SATBankLoop](../ATL/Complexity/SATBankLoop.lean) charges one additional round for detecting stabilization.

The final test is intentionally destructive. The root is first in the closure, so the first mask bit identifies a row containing it. Clearing just those live slots and reading the change flag decides whether any such row existed. This pass is separate from pruning and runs only after stabilization in the composed machine.

## Stable indices for local types

A local test needs membership by payload. A child address may have lost its own descriptor when duplicates were removed. [SATMembership](../ATL/Complexity/SATMembership.lean) therefore searches selected variants at every address and compares the emitted words. The source only needs a mark and a legal variant. A spare pin permits a child query to restore the parent cursor. The second operand starts at the exclusive end of the first.

The local sweep checks every original occurrence and its expansion in reverse address order. Repetitions and order do not affect a conjunction. [SATLocalFilter.agree](../ATL/Complexity/SATLocalFilter.lean) proves agreement with checking the distinct closure once. This separates traversal order from output order.

Each candidate gets an output cell even when rejected. Cell −4−j records the decision for mask j, so clearing a bit can preserve all subsequent subset indices. This choice pays for a full scan of the existing prefix on every append. The resulting quadratic cost in the number of candidates stays single-exponential in the input length. A separate [trace invariant](../ATL/Complexity/SATTypeLoop.lean) tracks the length of the written prefix. The earlier unconstrained accumulator interface would not supply that bound.

## Why the last descriptor changes first

[Subsets](../ATL/Util/List.lean) lists every subset of the tail before the copies containing the head. A big-endian mask in descriptor order implements exactly that recursion. [SATMaskTrace](../ATL/Complexity/SATMaskTrace.lean) combines the two half cycles. Carry out of the first half sets the head bit and carry out of the second half restores zero. Width zero still has one candidate.

A dense counter gives a reference implementation. A direct tape implementation can keep the mask beside the original descriptor flags. Each cell has capacity zero through four, determined by the flags. Only the retained variants consume bits, in their original order. For example, a single surviving negated continuation occupies the first membership slot even though it is the fourth possible variant. [SATChunk](../ATL/Complexity/SATChunk.lean) splits carry over adjacent words, so crossing an empty cell preserves a pending carry. The blank track represents the zero mask, eliminating a separate copying pass.

The continuation must return true after processing a locally rejected mask. False would abort traversal. Keeping the status of each candidate separate from the machine control bit is essential for enumerating all local types.

## Why the reverse search skips the anchor

The output table lists variants in the order plain, negative, step, negated step. An earlier address can emit a word equal to the current one. At a single address the four words are pairwise distinct. Their lengths separate all cases except a possible tie between a negation and a continuation, whose initial tags differ. [SATStable.order](../ATL/Complexity/SATStable.lean) proves that equal entries in list order must have strictly increasing addresses. This lets [SATPrior](../ATL/Complexity/SATPrior.lean) skip the whole anchor group.

The classifier finishes at −3. A forward pass locates the end blank and a reverse pass visits every constructor. Each test can read the original flags even while later rows already contain answers. An independent output track preserves those answers during searches. [SATReadRows.ordered](../ATL/Complexity/SATReadRows.lean) interprets the bits from left to right and recovers the exact list, irrespective of writing order.

## Comparing an explicit and a generated continuation

A G formula at one address can generate exactly the same word as an explicit X G at a different address. A comparison of addresses or constructor kinds would miss this case. [SATVirtual](../ATL/Complexity/SATVirtual.lean) specifies the emitted bits. [SATDispatch](../ATL/Complexity/SATDispatch.lean) removes shared prefixes, checks any remaining explicit tags and compares intervals on the original input. For X G the coalition of X must agree with the coalition used to generate the continuation, even if both children are identical. In the negated case the reader descends through the outer negation first.

The caller can keep the variants in finite control. The address pins survive both answers, and the next seek must allow any exit head from zero through B. The [selection specification](../ATL/Complexity/SATRetain.lean) keeps the first matching descriptor even when a later match has another kind.

## First occurrences and generated words

A selected address can lie inside the other interval, and two nested subtrees can end together. [SATPins](../ATL/Complexity/SATPins.lean) assigns independent Boolean flags to each cell. The reader distinguishes an exclusive end from either bit, even if another token starts there. A second flag track lets [SATTrial](../ATL/Complexity/SATTrial.lean) recover its cursor after comparison clears the work flags. Every seek and cleanup is charged.

The raw input carries no supplied pair. The reverse sweep visits each selected node and searches only strictly earlier marks. The result is a flag at the earliest occurrence of each syntactic payload. [Expansion](../ATL/Complexity/SATRepresentatives.lean) can skip later copies without changing the order of the closure. It must still account for collisions across generated and original entries, such as a G continuation that already occurs explicitly as X G.

## Supplied SAT subtree endpoints

The whole-input validator checks that the tape ends after the root. Reusing that last check on an internal subtree would reject a valid following sibling. [SATScan](../ATL/Complexity/SATScan.lean) reuses the pending bank and token loop with an arbitrary suffix and stops at the last pop. [SATBoundary](../ATL/Complexity/SATBoundary.lean) separately proves that consuming complete tokens preserves alignment with the original constructor marks. The caller can therefore distinguish an internal boundary from the end of the word.

## Supplied SAT closure words

[WLWW06, Definition 4.1](../BIBLIOGRAPHY.md#wlww06) specifies an extended closure as a set. Our implementation uses its enumeration to address rows. Equality of sets would leave the order unspecified. [TypeClosure.closure_preorder](../ATL/Satisfiability/TypeClosure.lean) exposes the existing order without modifying the original enumeration. [SATClosure.deduplicate](../ATL/Complexity/SATClosure.lean) shows that encoding commutes with keeping the first occurrence.

Equality of payloads is a syntax test only under a common signature. Each generated X copies the coalition mask of its own G or U. Generated words and words read directly from the input use one representation, so an explicit copy of a continuation shares the same closure index. The specification uses the tree parser to determine exclusive ends. A tape implementation must still pay for locating them.

## Supplied SAT indexing

The validator exits at the end blank with the temporary field already present. [SATIndex](../ATL/Complexity/SATIndex.lean) uses a read-only rewind and scans the three positive fields on this augmented word. Translating the combined path by two preserves the original addresses. A second header insertion would overwrite the existing field and charge unnecessary work.

[The marks](../ATL/Complexity/SATMarks.lean) identify occurrences. Two syntactically identical subtrees still have different starting addresses. The elimination closure instead removes duplicate formulas, so a separate equality argument is needed before assigning closure indices.

## Supplied SAT validation

The game tree reader expects three fields. Supplied SAT contains two. Writing a temporary unary one at addresses −2 and −1 makes the same mask and atom readers applicable without moving any input bit. [SATPrefix](../ATL/Complexity/SATPrefix.lean) specializes this operation to a known starting head at zero in four ticks. The existing AuxHeader routine also handles an arbitrary query cursor and needs a tag and a return scan. Translation by two preserves the time of every live step.

A positive signature alone admits a truncated or malformed tree. [SATValidation.agrees](../ATL/Complexity/SATValidation.lean) relates the tree check to the positive-player parser, including exact exhaustion. Zero atoms cannot generate a tree in this grammar. Zero players can parse syntactically but fail the supplied language guard.

## Supplied SAT input and matching counts

An estimate using the entire closure as the voting alphabet loses the mask accounting. Instead assign each X its operand and each G or U its own continuation. Closure obligations preserve inclusion in this occurrence list, even when the generated next formula repeats its source. Deduplication then charges each distinct slot to an actual mask. The two headers are unary, so unused names still consume bits.

Use the existing deterministic tape machine for SAT-009. [The transfer lemma](../ATL/Complexity/SATInput.lean) requires an answer on every word by a uniform deadline. The [matching count](../ATL/Complexity/SATMatching.lean) charges shared witness sweeps and per-row next scans along pruning. The separate recomputation bound is now proved by SATFullDecision.exponential.

## Explicit model checking

### Why keep the successor stream contiguous

The earlier lookup left the head near the selected truth bit on an already fenced tape. A separate caller supplied those fences and collected the answers. On adjacent fields each temporary fence can hide a bit needed by the next call. The [reversible step](../ATL/Complexity/SuccessorStep.lean) therefore saves the old symbol inside the same finite cell. A second component distinguishes an absent output from a false answer. Starting the result at the first table entry keeps the first free slot strictly before the next field, even when every field has width one.

Giving the machine a mark at every successor would hide the cost of finding fields. The [width transfer](../ATL/Complexity/DistanceStream.lean) exploits an invariant of the original encoding. The initial state and each transition destination use exactly the same number of bits. The [unary clock](../ATL/Complexity/StrideLoop.lean) then pays for generating all interior cuts and the return sweep removes them. This leaves a constant number of input marks per selected table, whose placement remains an explicit obligation.

The [interface proof](successor-stream.md) checks equality before discarding absent cells. Otherwise an extraction that silently skipped missing values could obscure an alignment error. The experiment lays out the next tape in Lean code. The physical transfer, including its cursor movements, is still pending.

### Why compare aligned menus

The pure two-counter algorithm left two costs unspecified. Each pair needs a comparison of the coalition digits and a truth bit for the reply. Moving a head repeatedly between two disjoint copies would require preserving two cursors. The [packed alphabet](../ATL/Complexity/PairCell.lean) instead puts two digit cells under one head. Their widths agree because the second menu is physically copied from the first. A bit at the delimiter tells the control whether to check that digit. Installing these bits from a contiguous reversed mask and clearing them are both charged.

### Why consume even a disagreeing reply

Short-circuiting the Boolean computation would leave the truth stream at an unknown offset when a new candidate starts. [FoldExecution](../ATL/Complexity/FoldExecution.lean) retains the accumulated answer in finite control and runs the remaining iterations. [WheelIndex](../ATL/Complexity/WheelIndex.lean) proves that the last read resets the stream exactly when the reply counter overflows. Both outcomes restore the same frame. The price is a quadratic number of pairs per row in its entry count.

### Why split successor lookup from the row query

The semantic target is a set of states, while the [local query](predecessor-machine.md) needs one bit per transition. The two sequences need not have the same length or order. Duplicates are essential because several choices may have the same successor. [GameQuery.stream](../ATL/Complexity/GameQuery.lean) identifies the required order. [HitSchedule.each](../ATL/Complexity/HitSchedule.lean) verifies one lookup per index on a separately fenced tape. Joining the calls requires physical transfers and preservation of the symbols under the fences, especially between adjacent fields. The two local costs cannot yet be quoted as the cost of a complete strategic instruction.

### Why index rows before execution

Atom sampling originally assumed the head was already at each row. Returning to the preceding row from an arbitrary label requires information about variable-length action tables. The binary encoding has no reserved row separator. Rescanning with a live stack would also require proving that the validator's scratch cells coexist with a partial vector and a tag fence.

The [row index](row-index.md) records positions while the row reader already knows them. A second bit on the same tape doubles the alphabet and avoids sharing the scratch area. The new proof pays for preparation from ordinary input and lifts earlier calls without changing their duration. Keeping the old contract and proving its identity specialization distinguishes a representation change from removing a hypothesis.

Testing the full system on a fragment required a choice about unsupported tags. Returning false on strategic instructions gives a precise independent language. It also exercises early exit after an arbitrary stack prefix. Interpreting an unsupported subformula as a false atom would be incorrect under negation.

### Why use two full profiles

Polynomial membership allows redundant comparisons when the entire transition table is explicit. Completing a coalition choice to a full candidate lets two identical menu counters enumerate candidates and replies. The [rank argument](../ATL/Complexity/RankAgreement.lean) explains why reversing the order of the mask bits is necessary. The [digit comparison](../ATL/Complexity/DigitAgreement.lean) then removes division from the implementation plan. This route deliberately pays for repeated candidates. Its squared row counts would be unsuitable evidence for the indexed linear-time target.

The new search agrees with the old sweeps on truth vectors. Reusing the old search's probe counts would conflate two algorithms. [CounterRegions](../ATL/Complexity/CounterRegions.lean) uses only the equality that the physical stack needs. [CounterCriterion](../ATL/Complexity/CounterCriterion.lean) leaves the costs of access, comparison, repeated rounds and restoration explicit in the machine hypotheses.

The targets come from [AHK02, Theorem 5.2](../BIBLIOGRAPHY.md#ahk02) and [LMO08, Theorem 3.1](../BIBLIOGRAPHY.md#lmo08). AHK gives a linear-in-transitions treatment of individual strategic objectives via game algorithms. The project makes two upper-bound questions explicit because the representation and the charged operations differ.

| Target | Question | What would settle it here? |
|---|---|---|
| MC-005 | Can all formula regions be computed in $O(mℓ)$ indexed operations? | Bound setup, indexing and each strategic objective, with the input and access assumptions stated. |
| MC-006 | Is the explicit binary decision language in P? | One finite deterministic decision machine must halt with the correct answer on every word within a uniform polynomial time bound. |
| MC-007 | Does hardness survive fixing the formula and restricting the game? | A log-space many-one reduction whose range has both restrictions. [Proved](transducers.md#complete-reduction). |
| MC-008 | Is the same encoded problem P-complete? | Combine membership and hardness for exactly the same language. |

### Why use a direct lower bound?

**Decision, through block 66.** Start from the polynomial-time decider in the definition of P. A two-player game challenges local claims about its computation. This avoids having to import a complete formal proof of hardness for alternating graph accessibility and then reconcile its terminal-vertex conventions with total game tables.

**Evidence and reuse.** [The writer](../ATL/Complexity/ChallengeBlock.lean) maps every input to a valid explicit instance and preserves both answers. The word language, local tape recurrence and fixed-query specification can be used independently. The [alternative graph and circuit routes](../THEOREM_CATALOGUE.md#model-checking) retain their own proof obligations. The hardness result supplies no decision-time bound.

### Why keep the slower evaluator?

**Decision, blocks 67–89.** Use the finite fixed-point theorem to bound the number of rounds by the number of states. This gives a simple reference semantics for the stack program. A polynomial simulation may use sequential scans, which makes the addresses and storage costs explicit without assuming constant-time indexed memory.

**What it bought.** [FlatEval.correct](../ATL/Encoding/FlatEval.lean) covers even malformed inputs. The validation and mixed-radix addressing proofs apply before choosing an objective solver. Truth vectors and the original model checker provide a comparison point for future optimized implementations. The [event counts](word-evaluation.md) identify which loops a time proof must pay for.

**Why stop short of MC-005?** The [self-loop family](../checks/SweepSeparation.lean) gives exactly $q^2$ probes with $m=q$ and a fixed two-node formula. No constant times $mℓ$ pays for these probes. AHK's argument uses a different way of solving the strategic objectives. The [indexed worklist plan](model-checking-plan.md) aims to charge each transition a bounded number of times per occurrence. Its preparation and whole-formula costs remain to be verified.

**When to reconsider.** If the indexed algorithm acquires a polynomial simulation on the same word machine, that proof could also supply MC-006. There is no mathematical requirement to finish two separate machine simulations. Preserve the reference evaluator for correctness comparisons regardless of which route proves membership first.

### Why build an actual decision-tape prefix?

**Decision, blocks 90–113.** Start at the first unimplemented operation on arbitrary input. An event such as reading an index hides the work of finding its width, validating its value and moving the head. [The prefix machine](decision-prefix.md) performs these operations with a fixed control and charges actual ticks. The hardness transducer has separate input and work heads and a write-only output. Reusing its timing claims here would require a simulation.

**What it bought.** The next routine can assume three positive sizes and an in-range start state. The original word is still available. The head is on the first row or the blank if the suffix is empty. The continuation must reject invalid rows and formulas. [RowHandoff.polynomial](../ATL/Complexity/RowHandoff.lean) isolates that remaining obligation on the original decision model. The same linkage and traversal lemmas can support later mask and menu scans.

**Why mark and restore?** A one-way skip would lose the boundary between the binary field and the label bits. Temporary work symbols retain the bit values while making that boundary visible. Repeating the width pass after comparison trades additional sweeps for a simple continuation contract. The quadratic prefix bound permits that trade for MC-006. It is not a proposed implementation of MC-005.

**When to reconsider.** The present continuation uses three work symbols. If the row implementation needs more, prove a time-preserving alphabet extension or encode the extra symbols on tape with an explicit cost. A new interface should retain the successful cursor position and account for rejection on arbitrary words.

### Why count with the input itself?

**Decision, blocks 114–125.** Use the unary atom and player counts as temporary counters. A zero found by moving left from a row could belong to the binary start index or any previous table. Instead, [the counted reader](../ATL/Complexity/CountReader.lean) tags the most recently read cell reversibly, finds the real blank before the word, and approaches the relevant count from the left. Each pass spends one unit. The last pass restores them all. The cost of returning across an arbitrary intervening word is included.

**Reuse.** [RowFields.reads](../ATL/Complexity/RowFields.lean) can start after any such intervening word, so the same control can read later rows once their boundaries are established. On success the next reader sees the original tape. On rejection it need not clean up because the decision has already been made. [TableHandoff.reject](../ATL/Complexity/TableHandoff.lean) justifies that decision for the first directory.

### Why stream a potentially enormous table?

**Risk.** A sequence of 65 binary menus fits in 195 bits and advertises $2^{65}$ successors. The input can end immediately after the menus. Allocating a table or scheduling an unconditional loop of that length would invalidate the intended polynomial bound on malformed inputs.

**Decision, blocks 126–138.** Keep one unary digit per menu, with the last player changing fastest. Increment only after a successful field read. Even a failed attempt is charged. The control never has to store the product. [The equivalence proof](../ATL/Complexity/MenuStream.lean) uses that product to relate this strategy to the existing capacity test. The two readers can reject at different times and still agree on the exact optional suffix. This is safe because no externally visible result depends on the state of a failed read.

**Evidence and limits.** [The loop](../ATL/Complexity/TableCycle.lean) reduces the general task to one field at a time. [The concrete one-bit machine](../ATL/Complexity/GuardedTable.lean) checks that the interface admits an implementation with real head motion, full carry and cleanup. It needs two flanking cells and a choice of one or two states in its control. The original word supplies neither a prepared frame nor a free test of the state count. The [directory theorem](../ATL/Complexity/DirectoryDecision.lean) therefore leaves a genuine continuation obligation. If an arbitrary-width reader requires additional tracks, charge their initialization and removal and preserve the original input contract. None of these tape bounds counts the indexed operations of MC-005.

### Why insert a zero pair?

**Decision, blocks 139–151.** Place two ordinary zeros at the known start of the directory. All action counts are positive unary codes, so the first adjacent zeros encountered on a backwards scan from the table are precisely the inserted pair. This avoids assuming that an arbitrary binary valuation ends with a particular bit. It also lets the earlier counted reader work unchanged. It sees only ordinary input on its path back to the player count.

**Cost and invariant.** Insertion, conversion to a guard and removal are part of the proof. Moving the visited-bit marks with the data lets [the cleanup](../ATL/Complexity/FrameExit.lean) recover the cursor without a separate register for table length. If the input language ever admits zero-sized menus, the backwards search argument has to be replaced.

### Why keep the one-bit branch?

**Decision, blocks 152–157.** For one or two states the only possible size/start prefixes are three fixed strings. [Bit dispatch](../ATL/Complexity/BitDispatch.lean) pays for the actual choice. The complete result tests composition across a second row and supplies a stronger quadratic bound in this restricted setting. It also gives an independent way to check the location of the query. A larger state count causes this machine to reject by design. Only the unrestricted row machine gives sound prefix rejection for every game.

### Why simulate a gap?

**Decision, blocks 158–175.** Reuse the comparison with the unary state bound. A successor can be separated from that bound by the start index, earlier rows, the current valuation and a changing profile counter. Sliding the state count next to each field would have to preserve all of these. Instead, [the simulator](../ATL/Complexity/GapSimulation.lean) retains their exact values in hidden symbols and pays for every crossing. Five extra work symbols suffice for the two input bits and three original work symbols. [AlphabetLift](../ATL/Complexity/AlphabetLift.lean) proves that the old tape code still works at its original cost on visible cells.

**Result and limits.** [The complete row](row-machine.md) runs uniformly for arbitrary positive state counts and arbitrary intervening binary data. The cubic field bound and quartic row bound are sufficient local budgets for MC-006. They make no optimality claim. This reuse does not settle MC-005, whose indexed access model charges different operations. A later loop over states must preserve the state count during each call. Crossed-out state units would invalidate the very comparison we just reused.

### Why change finite control dispatch?

**Observation, block 176.** The first trials of the nested one-bit machine took an impractically long time at a control boundary. The original selector used `Fin.cases`, defined in Lean 4.33.1 via `Fin.induction`. For the nondependent answer and transition functions here, only the current numeral matters. [ControlCase.agrees](../ATL/Complexity/ControlCase.lean) proves that a direct zero/successor match gives the same function for all controls. The earlier guarded continuation and the new bit branch use that selector.

**Interpretation.** This implementation change affects the host computation of a transition. It does not reduce the number of machine ticks used in the proofs. End-to-end tests exercise both branches, and earlier diagnostics check that previously observed tick counts remain reproducible. Host runtime and tick complexity should be reported separately.

## Why return to zero before marking instructions

Blocks 178–209 separate three obligations that initially shared one parser. Every successor needs the original state count, so the row loop copies it to the left of the word. Every query needs two other counts in different positions. A temporary unary header shifts both into the positions already supported by the field readers. The same negative region then counts pending subtrees. None of these counters has to coexist with the evaluation stack.

Restoring cell zero and every tape symbol makes the [validation result](validation-machine.md) reusable by any promised evaluator. It also permits a simple second pass with a larger alphabet. This choice pays for another game traversal. It avoids requiring a partial index from a rejecting scan or assuming that a semantic evaluator can handle arbitrary garbage. Prefix instructions have variable length, so stepping back three bits from the end could land in a mask or an index. A persistent mark on each tag start makes the next navigation theorem precise. The equality with the reverse instruction list specifies what that navigation must recover.

These are design choices for MC-006. The time bounds are conservative one-tape upper bounds. The indexed worklist goal in MC-005 and the quadratic example for fixed sweeps retain their separate cost models.

## Why place the stack beyond a blank

In blocks 210–238 the variable instruction widths made a forward index useful. A strict left move before each search avoids rediscovering the same instruction. The blank at −3 lets navigation ignore arbitrarily changing stack contents. The same boundary works for entry to the stack. A temporary return symbol distinguishes the caller from every other indexed tag. No unbounded address is stored in the finite control.

The [stack representation](reverse-execution.md) puts the top at the left edge. Growth and removal then leave every lower report in place. The tradeoff is a traversal to reach the top. Disjunction consumes the first vector progressively, so the first blank on each return is a moving boundary. Temporary tags on the second vector identify the next pair without a second numeric counter. A final sweep clears the tags. This choice exposes an exact quadratic term in the one-tape implementation.

Pushing bits at the left edge also fixes an order for collecting an atom. Visiting the rows backwards gives the required state order immediately. Rows have variable length, so this order needs a navigation proof of its own. A forward scan followed by an explicit rearrangement remains an alternative. The [copy schedule](../ATL/Complexity/AtomCopies.lean) isolates what either construction must achieve. The independent indexed algorithm for MC-005 has no obligation to use this storage discipline.

## Why reuse the index as a temporary counter

Blocks 239–267 address a limitation of the earlier copy experiment. Supplying an exact label address in a proof leaves the physical movement to that address unpaid. The new [selector](atom-selection.md) starts at the beginning of a vector and advances one cell per successful debit. Each digit has only four possible pairs of original and current values. Recording that pair allows recovery after underflow without allocating another register or reconstructing the original value from the distance travelled. The eight-state control does not receive the atom number or the index width as a parameter.

The same mechanism can select the designated state in the final report. This second use permits a destructive end marker because no further evaluation follows the decision. In contrast an atom may occur inside a larger formula. Its handler must restore all instruction marks, leave the input unchanged and return to the exact calling position.

The width scan had previously started with an empty negative half-tape. The new proof exposes its finite left context. A passive track preserves the instruction marks and the special atom fence while the six-symbol reader sees ordinary data. This avoids charging for recomputing the index or assuming the stack disappears during header access.

Descending row traversal preserves the existing stack layout. Repeated rescanning from the first row is a plausible way to locate predecessors within polynomial time, but the marker discipline and its time cost must be proved. The current row links specify the required calls and have no implementations yet. The design is directed at MC-006 only.

## Why shift only the answer component

Block 366 starts physical frame transport without moving the canonical word. Inserting a complete tape cell at A would also translate the remainder of the selected row, every later row and the formula. Their verified absolute addresses would then cease to apply. The 864-symbol stream representation already separates the original data symbol from an optional answer, so [ResponseShift](../ATL/Complexity/ResponseShift.lean) carries only that option.

The first row tag doubles as the future stop under projection: `replyCell` maps it to `MenuCarry.stopCell`, while absence at every other projected cell is blank. No new marker is needed in the data alphabet. The shift crosses one additional absent output before rewinding. This proves that the terminator remains clear instead of merely assuming space after B. Pointwise preservation of the data component covers the boundary case D=1, where the final answer reaches B and the terminator is at B+1. The construction is an implementation lemma for MC-006. It is not the equality `StreamTransfer.frame`, and by itself it does not supply the menu, mask or complete 72-symbol query tape.

## Why use a restoring overlay

Blocks 372–390 tackle the missing implication between producing an ordered sequence and executing the predecessor search. The earlier test harness extracted the generated bits and built a fresh frame. That operation had no head path. The new [staged query](staged-predecessor.md) keeps the word and report at their original addresses. A marked interval exposes exactly the unary menu, a shuttle reverses the instruction mask and the shift puts the first hit one cell after the stop. Reversing the mask is essential because the last player varies fastest and is encountered first by the right-to-left menu traversal.

A read-only projection would explain only the first read. The query also writes. Our solution exchanges blank with the projected symbol locally on an independent scratch component. Applying the same exchange on writes gives a reversible representation for every possible query symbol. The proof commutes with a live tick and therefore with a whole call, including rejection. The cost is a larger finite alphabet. Both the index and the simulated scratch share one head. A projection from the 864-symbol layer alone would lack the instruction information and the writable query state.

The final call uses the actual opcode address and persistent index. It derives both mask pins and obtains every nonnegative game bit from the input. One remaining separation matters for the next construction. The report at negative addresses is still supplied on the work component, and the marker layout identifies the selected table before the call. A preserved indexed stack lets us attempt this staging without losing the source. It does not by itself copy the report, write an output region or restore the workspace for a second invocation.

## Why restore the selection

Blocks 391–413 turn a staged predecessor call into a reusable operation on the indexed stack. The original interface needed a second copy of the report plus several size-dependent marks. A specification that supplies them cannot account for their construction time. The separation between the stack delimiter and cell zero gives a fixed landmark. Moving the source cursor left from the first separator allows the destination to grow left from −1. The source remains on the persistent component while the copy grows on the work component. Testing only singleton stacks with small games would miss overlaps once q exceeds four.

The same word contains the counts needed for the row directory. Moving a row cursor once per unary atom unit and then once per complete player menu avoids any player or atom bound in the control. The next row mark terminates a table. At the final row the first opcode supplies the missing mark. That opcode can also be the active instruction, which is why the return pin has a separate component.

The [restoring query](restoring-query.md) deliberately retains the selected flag. The caller can process a true or false answer before deciding when to advance. The separate navigation call answers a different question, whether there is another row. Descending order is useful for constructing an ascending vector by prepending each newly computed bit. An independent output area will be needed because replacing the old report one bit at a time changes the input to later queries. The enlarged alphabet is finite, and carrying the output area and integrating it with existing stack operations remain proof obligations.

The [two-state overwrite example](restoring-query.md#a-failure-of-immediate-overwrite) verifies this risk even for a deterministic game with no choice. The error concerns the order of reads and writes. The next construction will retain the old region until the final predecessor query has returned.

## Why keep two generations of a region

Blocks 414–436. The overwrite example above explains why the source must survive until row zero has queried it. A result component aligned with the old frame avoids a second head and a variable-distance address register. A descending traversal can prepend by searching for the first unfilled position from the right. The separator already belongs to the source. It also bounds the final copy. This costs a fresh walk per row but gives a uniform [machine proof](region-decision.md) on unbounded games.

A query returning false is ordinary data. Interpreting it as a loop exit would silently drop a suffix of the computation. Each writer therefore returns success, and only row navigation can end a sweep. A similar separation matters for temporal iteration. A false target or an unchanged vector says nothing about the number of rounds left in this implementation. A unary clock uses the existing q positions and pays for returning to the opcode.

The X fragment provides an end-to-end check of the tape representation. Bootstrapping the extra component from raw bits, charging tag dispatch and rejecting unsupported instructions are all essential for a language on words. Adding a local G call alone does not extend this language. Strong U also requires preserving the guard when the two input frames contract to one. The alignment hypothesis in FrozenFinish.untilCall isolates that missing operation. The proposed next step is to run two projections of a pair contraction on separate components, then combine corresponding cells.

## Why save the second operand in place

Blocks 437–446. The two-copy proposal in the earlier note would require a proof that no copied separator or older report remained on return. The [actual alignment](explicit-completeness.md#from-two-frames-to-strong-until) exploits the stack orientation. Contracting two reports leaves one at the old second address. It suffices to copy the second report alone before the left projection overwrites it. A single synchronized map then has the guard and target it needs. One structural separator locates the target even when every bit in both frames is identical.

The resulting one-tape classification answers the binary decision question. The old X-fragment decider remains a useful regression because its policy deliberately rejects temporal tags. The complete language has no such filter after validation. The missing upper bound for the full language is discharged without adding a test for the fixed-query restriction.

## Why rank proposals by source and mask

Blocks 447–469. The [sparse construction](sparse-regions.md) implements the two-stage move at a particular state. A proposal is a local choice. Two states can have the same menu and the same proposed tuple but different responses. [ProposalOrigin](../checks/ProposalOrigin.lean) checks a two-state example. With one self-loop at each state and only state zero satisfying the goal, dropping the source from the key gives state zero a spurious response to state one. Reading the A-moves in AHK02 §5.1 as source-indexed avoids this error.

For a varying number of players, a full mask scan per joint move introduces an unwanted factor. We considered a mixed-radix odometer with precomputed strides. A prefix traversal gives a shorter proof. The active directory skips forced players, and each remaining internal prefix has at least two children. Every leaf emits a rank, including the sole leaf for a completely forced row. Horner extension leaves a partial rank unchanged at an outsider but still enumerates every possible reply. Parallel edge occurrences survive the zip with the successor array.

The old and new worklists can pop vertices in different orders. The transport theorem therefore compares final marks under a graph bijection. The counted events use bounds on the new worklist itself. In particular no equality of pop order or queue traces is assumed. The next step is to remove repeated preparation in the executable interface and prove the indexed access costs needed for MC-005.

## Why share tables and use linked occurrence slots

Blocks 470–500. The earlier sparse evaluator justified the rank order and final marks. It could still reconstruct a function-valued game for a stopped guard or recompute widths over a dense player list. An input table of labels, menus and successor arrays makes the boundary precise. We keep the original mask addresses of nontrivial menus and choose the source or stored target as each successor is needed. The guard affects no other part of the arena. All operators share one preparation.

The initial plan used degree counts and prefix sums for contiguous adjacency. Instead the [index program](indexed-graph.md#adjacency) assigns one link slot per occurrence. Processing the last edge first reproduces both reference lists exactly. Prepending needs constant many bank operations and keeps repeated edges distinct. Two passes can share the endpoint arrays. The implementation uses extra link words and gives up contiguous traversal within a row. This tradeoff avoids both sorting and a separate offset allocation proof.

The order of pending work matters when comparing executions. Pushing one predecessor at a time would reverse a row. Reserving its degree first allows downward writes and preserves the exact order. The proof charges unmarked incoming occurrences twice, once for delivery and once for the resulting pop. It also bounds the largest stack address. This explains why a queue with repeated entries still has a linear bound.

The functional bank in Lean represents single-address update in the indexed model. The interpreter can traverse a chain of closures to answer a read. Timing that operation would measure a different implementation. Conversely, a bound on these graph programs cannot silently pay for producing the endpoint arrays. This gap motivated the [direct writer](direct-endpoints.md).

## Why interleave the endpoint writes and retain old bit rows

The adjacency builder expects two contiguous edge streams in reverse slot order. A profile already determines both edges when its projected rank is known. Keeping a second rank buffer would require another pass and a storage argument. A descending remaining count gives both addresses immediately. The proof must protect the earlier slots of each half separately. This is also why a redirected leaf consumes its successor position.

Dense setup reads each row backwards so that a stack height addresses the next active player directly. Singletons still contribute a factor of one and consume no digit steps during later traversals. Otherwise a single-profile game with k players could cost k steps at every temporal node.

For strong U the guard may be consulted throughout the solve. Reusing an operand row too early could change a later lookup. Giving each instruction a fresh row keeps every operand stable at the cost of qℓ bit slots. This simplifies the [address proof](../ATL/Complexity/RegionAddress.lean). Storage reuse can be studied separately. This leaves an obligation per operator to show that a call computes its temporary vector once and pays for all indexed operations before the next instruction.

## Why expand X before the counter worklist

The [earlier sharing experiment](direct-endpoints.md#call-count-experiment) showed that a function returning correct bits can repeat a complete solve on lookup. X isolates this issue. One proposal may occur in every outgoing slot of a state. Recomputing its conjunction at each incoming occurrence could turn two linear scans into a quadratic traversal.

The [X instruction program](strategic-next.md) stores all conjunctions before reading any of them. A live occurrence in the second pass performs one temporary read. The simulation also bounds the register values, child offset, result address and the return to the scheduler. The same instruction set handles final projection. These proofs separate the graph work from the still coarser endpoint generation and the remaining temporal calls. Extending the worklist requires retaining both forward and reverse indices at once.

## Why keep two ordered indices

The responder worklist needs incoming rows for notifications and outgoing degrees for eligibility. The forward program already produces the exact adjacency order. Reusing its local return point and reversing the input ports avoids a second independent index algorithm. Carrying the inactive rows through the pass prevents the reverse build from destroying the degree bank. Keeping the full outgoing rows uses more storage than just keeping degrees but lets the existing correctness theorem apply directly.

The [counter simulation](strategic-worklist.md) preserves the old queue order by reserving an entire incoming row before filling downwards. Parallel occurrences can then notify the same predecessor several times. Marking before delivery and skipping a previously marked vertex keep each row expansion unique. Testing only final truth values would miss bugs in the reservation cursor or dead stack storage. The new diagnostics compare every work bank, including boundary cells.

Having one machine for both polarities also makes the original-state cutoff explicit. A safety violation can be a target only at an original state. For U the writer reads the guard while the counter reads the goal. Their roles differ at time zero. We retain separate references until the complete result row is installed.

## Why count transfers separately from final memory

A correct endpoint bank could be produced by first reading every successor, including those discarded by a false until guard. The original effect theorem could not distinguish this from skipping the read. The [instruction trace](indexed-writer.md#exact-effects-and-traffic) measures actual loads and stores, including incomplete writes at intermediate program counters. The [mutation experiment](../checks/WalkMutations.lean) exhibits the distinction on a six-profile row.

A second concern was implicit clearing of the traversal stack. Each descent installs both words before the matching return, so arbitrary old cells suffice. Passing these same banks across rows avoids assuming a free reset. The next preparation proof should use the analogous live-prefix discipline for player and radix banks.

## Why separate directory construction from a query

An all-forced menu has a single profile regardless of the number of players. A dense initialisation loop still reads every menu size, including for a formula containing only an atom and negations. The [forced family](menu-preparation.md#separation-for-the-dense-driver) keeps both the transition count and node count independently selectable. It rules out absorbing the cost of this scan into an absolute constant multiplying mN.

Menu sizes depend only on the game. Store absolute player identities and radices separately and reuse the result across formulas. [MenuReuse.all](../ATL/Complexity/MenuReuse.lean) quantifies over the formulas after establishing one valid cache. The menu field of the query may be stale because the prepared directory determines those choices. The [identity check](../checks/MenuIdentity.lean) explains why the active count and the profile count alone do not identify a cache. The remaining input costs include formula instructions and mask access.

## Why store formulas in prefix order

The [binary parser](../ATL/Encoding/Instructions.lean) and [postorder evaluator](../ATL/Complexity/SharedSchedule.lean) agree after reversal. Emitting occurrences in prefix order permits sequential writes from the tree. Fetching backwards then puts the right child on the evaluation stack first. For strong U this places the guard above the goal, as required by the two graph phases.

Each occurrence owns its scalar fields. A strategic occurrence uses the same address for its mask, so indexed reads need no further copying. [TreeSeparation](../ATL/Complexity/TreeSeparation.lean) shows why the initial copy still matters. With unbounded k, even an empty coalition can have a long explicit mask. Report formula payload and constructor count separately, and distinguish a [query on stored code](formula-fetch.md) from compiling the tree for each call.

## Why distinguish a label read from building the label bank

A point call needs one column across q states. Copying all p columns on every call would introduce a factor depending on unused propositions. The [row-major program](label-addressing.md) computes the selected address directly. The first-halt comparison prices that choice independently of the rest of the solver. An input already organised in rows of words can supply the bank directly. For a nested vector interface we also give a charged conversion, with a frame theorem so the result can be retained across queries.

## Why count pending references separately

One constructor per output address gives a safe upper estimate of N slots for a compiler list. Each pending handle also represents a distinct nonempty piece of the unvisited tree. Combining the two counts yields the [sharp capacity](compiler-stack.md) and exposes the role of traversal order. The proof guides allocation even when the executable controller receives no node count. A future implementation must explain how the capacity is supplied or grown.

## Why the product theorem uses two input interfaces

The earlier plan proposed replacing the compiler's pending list with physical stack cells. A review of [AHK02 §2.1 and Theorem 5.2](../BIBLIOGRAPHY.md#ahk02) and the existing [indexed contract](model-checking-plan.md#two-statements-to-prove-independently) identified the actual obligation. The time bound must cover every formula occurrence, graph construction, controller transfer and output step in a stated indexed model. The paper does not prescribe a physical stack. The new [indexed machine](../ATL/Complexity/ActiveMachine.lean) has no syntax tree or dense input ports. Its representation predicate has a witness for every instance. All work after entry is charged.

A user starting with dense tables also needs a cost for building the index. The [dense theorem](../ATL/Complexity/ModelCheckingDense.lean) pays for it, including opening constructors and copying masks. The [alphabet family](../ATL/Complexity/DenseAlphabet.lean) explains why that distinction is substantive. The public [theorem guide](ahk52.md) states the implementation assumptions, price quantifiers and separate binary language. Physical reservation, a RAM compiler and host runtime measurements remain useful independent refinements. The next reference obligation is the exponential upper bound for satisfiability.

## Reusing the comparison table · 23 December 2026

Keep the predecessor pair live to avoid subtracting a width from a variable address. Move the source offset into the static plan. For challenge pins, rotate only while emitting the edge so the original label and question retain their index. The second graph changes the start field alone. Reuse the row calls after restoring the counters. The [checked cut](coalition-refinement.md#left-table-and-right-frame) leaves the final composition open.

## From the comparison writer to single-tape time · 23 December 2026

A common reduction for all positive caps is possible because caps constrain the one-player output only. Exact negative answers prevent malformed encodings from witnessing hardness. For the upper bound, a generic Driver can inspect arbitrary data in one transition. Use a finite pair of local passes instead. Forward control carries pushed bits and reverse control can carry popped successors. [First halt](../ATL/Complexity/DoubleSweepTime.lean) counts each return to the left edge, including the last one.

## Routed stacks and postfix evaluation

The installed physical controller splits a stack operation across two ticks. Counting a half-written push as a final state would be unsound. Use Local.observation to recover an even first halt, then charge one further sweep to read the bit. For arbitrary postfix words, a rank argument covers truncated instructions independently of all assumptions about code generation.

## Loading and writing comparison cells

The earlier fifteen-lane criterion suffices for the loader in isolation. During the table traversal, cursor logs must survive every cell. Keep a twenty-lane layout and state explicitly which lanes are unreadable by the embedded writer. Check for the presence of a row marker, including the false delimiter for an empty menu. The theorem on a cell assumes an encoded menu and leaves validation to the prefix.

## Comparison from prepared tables

Keep the width, the remaining rounds and the two final query indices distinct. Reusing the traversal indices for the queried pair would lose both addresses during rewind. Use a separate unary countdown and keep the query headers out of reach of the two loops. Count the last failed guard on each loop, even when a dimension is zero. A finite controller starting from prepared tables does not establish a polynomial one-tape decider on raw words.

## Comparison from the indexed output

Keep the output of the shorter menu stream intact until both streams are empty. Do not initialize the zero headers for free. Count their creation in the last routing sweep. For executable regression checks materialize the vectors between sweeps. Reading a function-valued snapshot can recompute previous transitions. The separate snapshot identity test checks that materialization preserves every lane.

## Comparison from label streams

The two boards may have different widths. Preserve the width belonging to each board and restore the mask between boards. Check concrete grouped output against proposals independently of the sweep transitions, including multiplicity. A finite comparison suffix still requires a bounded input computation handling every malformed word.

## Fixed cap comparison on arbitrary words

Compile validation with a rejecting exit. The syntax reader may finish with an error and either model call can fail. The second call must preserve the translated first board. Rejection skips every subsequent computation. A legal negative instance still runs the comparison. Both cases yield false in the decision language.
