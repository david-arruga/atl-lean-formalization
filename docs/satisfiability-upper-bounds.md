# Two upper bounds for ATL satisfiability

[Catalogue](../THEOREM_CATALOGUE.md#satisfiability-validity-and-reductions) · [Existing Lean components](satisfiability-complexity.md) · [Lower bounds](reduction-sources.md)

The class target is deterministic EXPTIME on finite encodings. Let k be the positive number of agents, L the original formula tree node count, q the number of occurrences of strategic X, G or U, and B the bit length including headers. Use the original grammar, dense masks and a common atom width as in [payloadBits](../ATL/Satisfiability/CTLReduction.lean). Then $B\ge 3L+kq$. Cost claims about the source's formula length and this payload need separate statements.

**Decision.** [The full binary decision](#full-binary-decision) proves the uniform supplied-signature CGS upper bound by type elimination. Keep the automaton characterization as a separate classical theorem with a fixed-signature time analysis. The procedures below are mathematical constructions, with links identifying the parts already in Lean. The [certificate search](../ATL/Satisfiability/Decision.lean) is a separate terminating decision procedure with no discovery-time estimate here.

## Fixed player set and tree automata

[VD03](../BIBLIOGRAPHY.md#vd03) announces a reduction to alternating tree automata. [GvD06 Cor. 45, Def. 48, Prop. 49, Thms. 50–52 and Remark 53](../BIBLIOGRAPHY.md#gvd06) give the construction and the restriction on the player count. [WLWW06 Thm. 1.1 and §3](../BIBLIOGRAPHY.md#wlww06) distinguish the other input conventions.

The [Lean regular tree theorem](../ATL/Completeness/Branching.lean) uses a common move count $u=4L(1+2\cdot 2^k)+1$ and branching $d=u^k$. For fixed k this is polynomial in L. Each direction denotes a full profile. Truth at the root depends on the labelling, so the remaining problem is to choose a label at **each input node**, shared by all automaton copies reading it.

[SAT-012](atl25-01.md#sat-012--from-local-obligations-to-infinite-branches) now proves language equality and the nonemptiness reduction. The [transition](../ATL/Satisfiability/TreeTransition.lean) disjoins proposals and conjoins completions for positive X, reversing both operations for negative X. The [progress proof](../ATL/Satisfiability/TreeProgress.lean) forces a smaller deadline on every repeated eventuality. A dual clash excludes acceptance of a false root. The [alphabet projection](../ATL/Satisfiability/TreeAlphabet.lean) shares repeated atoms across all copies and preserves truth. The [finite DNF](../ATL/Satisfiability/TreeMachine.lean) is a semantic construction. [SAT-030](atl26-02.md#why-the-bound-holds) evaluates the transitions on profiles directly and gives a single-exponential indexed clock for the original automaton.

### Accounting for the alphabet and nonemptiness

[The pair proof](atl26-01.md#uniform-choices-at-each-address) supplies the semantic argument. [The indexed solver](atl26-02.md) supplies a time bound starting from a typed input formula. It shares a prepared cache, scans projected letters and relation candidates, compares syntax structurally, decodes profile coordinates and computes two nested fixed points. With $n>0$ players and $m$ nodes, [`Run.nonempty_time`](../ATL/Satisfiability/TreeTime.lean) bounds the charge by $2^{c_n(m+2)^{n+2}}$ for an explicit coefficient depending only on $n$. The [logical charge](atl26-01.md#what-the-clock-counts) has the same Boolean answer.

**Earlier proof plan.** The outline below motivates the pair argument. The implementation uses representatives meeting the current bound and direct tests on profiles. It needs no minimization or separate circuit compiler.

[MS95 Thm. 1.2](../BIBLIOGRAPHY.md#ms95) supplies the qualitative simulation into nondeterministic tree automata, retaining Büchi acceptance in this case. Below is a separate proof plan for an explicit bound. It avoids applying an unspecified exponential algorithm to a transition table that may already be exponential in the formula.

Let h be the number of states and a the number of occurring atoms. The projected alphabet has at most $2^a$ letters. For one letter, use a shared Boolean circuit for the transitions. The next rules use at most d profile occurrences per modality since the completions partition the profiles. The Boolean rules and the single-step unfoldings refer to already constructed tests or child obligations. The circuit has polynomial size in h, d and the formula representation. Use the verified projection and bound the cost of constructing the shared circuit.

**A direct Büchi construction.** Use pairs $(U,O)$ with $O\subseteq U$ of active states and states still waiting for a visit to the accepting set F. Start with the initial state alone in U and empty O. At each node choose a single letter and, for each active state, a set of direction-state pairs satisfying its positive transition. Use the same choice for every occurrence of that active state there. For each direction j let $R_j$ be the resulting relation from active states to their j-successors. Send to that child

$$
U_j=R_j[U],\qquad O_j=R_j[D]\setminus F,\qquad
D=\begin{cases}U& O=\varnothing,\\ O&\text{otherwise.}\end{cases}
$$

Require empty O infinitely often on every branch. A successful finite branch can terminate with no child obligations. Empty U propagates as an accepting empty pair. A false transition has no legal choice.

- From an accepting pair tree, unfold the recorded choices. An infinite thread avoiding F after some point would remain in the waiting sets after the next reset on its branch. This contradicts subsequent resets.
- Conversely take a finitely branching accepting run. At a fixed input node and automaton state, choose a representative occurrence minimizing the maximum remaining length of a prefix that avoids F. Such lengths are finite for nonaccepting occurrences by finite branching and absence of an infinite avoiding branch. Use zero at F and count a terminal nonaccepting occurrence as one. Each waiting thread strictly decreases this number until it visits F or ends, because a selected child representative can only improve the bound. Representatives at the same input node use the same letter. After a reset there are finitely many active states, so the waiting set empties again. This explains why merging copies needs a progress argument.

There are at most $3^h$ pairs and $2^{dh^2}$ possible families of successor relations per pair. Enumerate the letters and relations and test legality before building a finite Büchi game. The existential side chooses the letter and relations, the universal side chooses a direction. A position with no legal existential choice loses. A strategy unrolls into a labelled tree because every input address has a unique direction prefix. Conversely a pair tree supplies a strategy. A polynomial-time solution of this explicit game gives a single-exponential bound when k is fixed, h is linear and a ≤ L. The implemented solver computes the fixed points on lists and charges the operations explicitly. The pair count and the full cost bound are independent of any numerical estimate in MS95.

### Why varying the signature matters

In [WLWW06 §2](https://www.cs.ox.ac.uk/people/michael.wooldridge/pubs/jlc2006.pdf#page=7), each of k players can separately force either value of its own next-state proposition. By combining the disjoint singleton proposals, every bit vector must occur at some immediate successor. Different vectors require different labels, hence at least $2^k$ distinct successors. A simultaneous bit game realizes the requirement. This is a lower bound on branching in terms of **players**. With dense k-bit masks this particular formula already uses $2k^2$ mask bits. It does not show a double-exponential lower bound for satisfiability. It defeats the fixed-degree polynomial argument for that automaton construction.

### Sharp bounds for independent choices

[Branching](../ATL/Satisfiability/Branching.lean) specializes the observation to the repository's original CGS grammar. For positive k the formula is

$
\bigwedge_{a < k}\left(\langle\!\langle\{a\}\rangle\!\rangle Xp_a
\land \langle\!\langle\{a\}\rangle\!\rangle X\neg p_a\right).
$

For a requested bit vector, take each player's move for its own requested bit. The resulting profile completes every chosen singleton move simultaneously. Reading the labels at the resulting state recovers the vector. This gives an injection into the actual successors even when other profiles share destinations. The proof works for arbitrary state and action types.

The following exact minima are consequences of this construction in the explicit CGS convention. [The full bit table](../ATL/Satisfiability/BranchingWitness.lean) uses the base-two code of the profile as its destination. It satisfies the formula at every state. [The sparse table](../ATL/Satisfiability/BranchingRows.lean) keeps those menus at the all-zero root and gives each other state a unique self-loop. The root is itself an outcome. Any finite satisfying table has at least $2^k$ profiles at the root and at least one profile at each of at least $2^k-1$ other states. Both minima hold together in the sparse witness.

| Players | Distinct successors required | Minimum table entries | Syntax nodes | Mask bits | Entire formula word in bits |
|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 3 | 9 | 2 | 35 |
| 2 | 4 | 7 | 22 | 8 | 84 |
| 3 | 8 | 15 | 35 | 18 | 143 |
| 4 | 16 | 31 | 48 | 32 | 202 |

[Encoding](../ATL/Satisfiability/BranchingEncoding.lean) uses one real conjunct as the seed. Expanding conjunction through negation and disjunction gives $13k-4$ nodes. For $w=\lfloor\log_2(\max(1,k-1))\rfloor+1$ the canonical formula word contains

$
2(k+1)+3(13k-4)+2k^2+2kw
$

bits, charging both headers, constructor tags, masks and atom indices respectively. The exact length concerns the formula word alone. The table entry count concerns joint profiles, without charging their binary fields. The bound is exponential in k. It supplies no runtime lower bound for a decision procedure.

The [regression](../checks/Branching.lean) checks the lengths and sparse counts above. For two players, redirecting destination 11 to 00 preserves the number of entries but loses a required successor. The executable checker accepts the two witnesses and rejects the modified table. The general SAT acceptance theorem uses the verified decision interfaces, without executing the exponential search for these examples.

## Variable player set and elimination

[WLWW06 Def. 4.6 and Lemmas 4.7–4.9](../BIBLIOGRAPHY.md#wlww06) repeatedly remove types that fail a next-state condition or an eventuality witness condition. They work with ATSs. Lean constructs CGSs directly. The [representation comparison](model-representations.md) concerns equality of satisfiability under the game assumptions. Translating an input game is unnecessary for this formula-only decision problem.

| Source obligation | Implementation and qualification |
|---|---|
| Extended closure and local types | [TypeClosure](../ATL/Satisfiability/TypeClosure.lean) counts raw syntax and single negations. [LocalType](../ATL/Satisfiability/LocalType.lean) filters subsets by Boolean and temporal rules. [SATBuildTypes](../ATL/Complexity/SATBuildTypes.lean) constructs their indexed vector on tape. |
| Realize each relevant next choice | [Voting](../ATL/Satisfiability/Voting.lean) and [OneStepGame](../ATL/Satisfiability/OneStepGame.lean) distinguish signed profiles from legal digits. The latter include an extra digit. A proper coalition's proposal can be answered by an outsider using the residue. |
| Positive U and negative G | [Witness](../ATL/Satisfiability/Witness.lean) computes one vector per height, using the previous height and the filtered directions. A goal can finish immediately. A pending branch needs a nonempty direction list and a matching marked child for every required direction. |
| Eliminate simultaneously | [Elimination](../ATL/Satisfiability/Elimination.lean) collects distinct requests, shares their final vectors over all rows, and uses the same input family for the entire round. Its fuel is the initial number of rows. |
| Accept if a surviving row contains the root | [EliminationTruth](../ATL/Satisfiability/EliminationTruth.lean#L58) proves that a false rejection flag is equivalent to satisfaction in a generic model. The scheduled model proves existence. The Boolean decider need not construct that model. |

### A global bound on matching calls

The table gives a paper estimate. [SATMatching.encoded](../ATL/Complexity/SATMatching.lean) proves the same final bit bound with a slightly looser intermediate exponent. The unit is a candidate/profile test.

Write $R_0$ for the initial row count, R for the current count, m for the number of distinct next slots, E for the number of different witness requests in one round, and $P=(2m+1)^k$. By [types_length_le](../ATL/Satisfiability/LocalType.lean#L54) and deletion, $R\le R_0\le 2^{4L}$. Each row is contained in the closure. Each requested formula produces at most one eventuality, so $E\le 4L$. A signed direction list has length at most $(2m)^k\le P$.

| Stage | Bound on matching calls | Reason |
|---|---:|---|
| Next tests in a round | $R^2P$ | R parents, at most P digit profiles, at most R candidates. No matching calls if m = 0. |
| One witness vector at height R | $R^3P$ | R layers, R cells per layer, at most P directions and R candidate children. |
| All witness requests in a round | $4L R^3 P$ | Each distinct request has one shared sweep. |
| All rounds | $(4L+1)R_0^4 P$ | At most $R_0$ invocations of prune, with no invocations when $R_0=0$. |

The two scan estimates are [table_spec and next_spec](../ATL/Satisfiability/MatchingCost.lean). The Lean recurrence charges a shared table for each distinct request, scans next for each row and follows prune until equality or fuel exhaustion. It includes the stationary round. The list of requests is defined by the same expression as in elimination. The [instrumented execution](../ATL/Complexity/SATMatchingExecution.lean) now realizes this sharing. Its two projections recover the ordered survivors and the exact recurrence. A [three-row test](../checks/SATMatchingExecution.lean) checks that the table contributes 14 calls just once.

**A sharper count for explicit masks.** [SATInput.slots_le](../ATL/Complexity/SATInput.lean) proves $m ≤ q$ by closure induction. Each X contributes its operand, each G or U contributes its continuation. The parser bound includes both terminated unary headers and gives $k+p+2+3L+km ≤ B$ for p declared atoms. The formal proof uses $4L ≤ 2^{4L}$ and adds the two parts of a round by doubling their common bound. Over all rounds the exponent is at most $20L+2mk+1 ≤ 7B$. The sharper paper estimate below is optional.

Since $2m+1\le 3^m\le 2^{2q}$, we have $P\le 2^{2kq}$. For $L\ge 1$, $4L+1\le 2^{3L}$. Combining these inequalities with the header-independent lower bound on B gives

$$
(4L+1)R_0^4 P\ \le\ 2^{19L+2kq}\ \le\ 2^{7B}.
$$

The estimate also handles a formula with no strategic nodes. The signed and legal menus have different sizes there. The bound depends on charging a full mask at each occurrence. A source encoding with binary agent names or shared subtrees needs its own size proof.

### Validation on the decision tape

[SATHeaders.advance](../ATL/Complexity/SATHeaders.lean) consumes exactly k+p+2 steps on two positive unary fields. A zero value or missing delimiter rejects within B+1 scan steps by [HeaderSequence.failure](../ATL/Complexity/HeaderSequence.lean). [SATPrefix.write](../ATL/Complexity/SATPrefix.lean) first spends four steps preparing the extra field to the left of the word. [TreeReader.reads](../ATL/Complexity/TreeReader.lean) then costs at most 42(B+5)⁵ on the augmented tape. Thus the first halt occurs within 43(B+5)⁵ steps on every word.

[SATValidation.run](../ATL/Complexity/SATValidation.lean) preserves the input and both extra bits on success and exits at address B. [SATValidation.transfer](../ATL/Complexity/SATValidation.lean) handles rejection and absorbs validation into the exponential budget if a single continuation starting there decides every valid instance in at most 2^((B+2)^d) steps for some fixed d. Constructing that continuation remains open.

### Indexing on the decision tape

For an accepted word of B bits, [SATIndex.index](../ATL/Complexity/SATIndex.lean) starts on the end blank. Rewinding takes B+4 steps on the augmented word. Scanning the three headers takes at most B+2 more. Including the marking pass gives at most 46(B+5)⁵ steps after validation. [SATPrepare.complete](../ATL/Complexity/SATPrepare.lean) gives a first halt within 89(B+5)⁵ on every input, including failures.

The data track preserves all original bits. The mark track records each constructor start, excluding the headers, masks and indices. For L nodes, [SATMarks.traverse](../ATL/Complexity/SATMarks.lean) visits the marks in reverse and stops at address −3 in exactly B+5+3L additional steps. This measures navigation alone. [SATPrepare.compose](../ATL/Complexity/SATPrepare.lean) adds the preparation budget to the cost of a continuation starting at the end blank on the indexed tape.

### From marked positions to closure words

[SATIntervals](../ATL/Complexity/SATIntervals.lean) reads each marked address i as a prefix tree. Its half-open interval ends at the word length minus the remaining suffix length. Reading all marks in ascending order recovers the preorder list with repetitions. Two such slices at a common signature agree exactly when the subformulas agree syntactically.

[SATClosure](../ATL/Complexity/SATClosure.lean) emits each slice and, unless it starts with negation, its negation. For G and U it also emits X with the same mask applied to the slice and the negation of this continuation. [SATReadback.prepared](../ATL/Complexity/SATReadback.lean) proves that the first successful halt supplies enough information to recover the exact ordered closure after removing duplicates. The function reconstructs the two headers from the data track.

For B input bits and L nodes, [volume](../ATL/Complexity/SATReadback.lean) bounds the raw list by 4L words and 4L(2B+6) payload bits. Each word copies at most B original bits plus a mask and two three-bit tags. This estimate excludes separators, temporary storage and execution costs.

### Cost of one subtree endpoint

[SATPending.first_zero](../ATL/Complexity/SATPending.lean) starts at one, consumes one pending operand per token and adds its arity. After n tokens the count is at most 1+n. It first reaches zero after exactly the subtree node count. The bound concerns completed token updates. The machine pushes the children before popping the parent.

[SATScan.subtree](../ATL/Complexity/SATScan.lean) allows an arbitrary suffix after the tree. Its concrete loop charges the token reader and the bank operations. [SATEnd.prepared](../ATL/Complexity/SATEnd.lean) applies that loop to the actual tape returned by preparation. Starting at a marked address i, a call takes at most 42(B+5)⁵ steps and exits at the exclusive end given by SATIntervals.stop. This is a later constructor mark or the end blank. The output tape equals the input tape at every address.

### First occurrences on one tape

The following bounds count transitions of fixed deterministic machines on a B-bit input. The flags and the prepared input share a finite product alphabet. All tracks move with the same head.

| Operation | Upper bound | Entry and exit |
|---|---:|---|
| [Compare intervals](../ATL/Complexity/SATClear.lean) | (B+1)(4B+25)+8B+32 | Start at the first cursor with four flags. Delete them even on disagreement. |
| [Compare subtrees](../ATL/Complexity/SATCompare.lean) | 85(B+5)⁵ | Two selected starts. Locate both ends and compare. Finish at the second end. |
| [Classify one occurrence](../ATL/Complexity/SATFresh.lean) | 87(B+5)⁶ | From the selected mark, search earlier marks and return to it. This bound also covers stamping the answer and moving to the preceding position. |
| [Classify the entire input](../ATL/Complexity/SATClassify.lean) | 91(B+5)⁷ | Start at zero with the binary word. Reject invalid inputs or finish at −3 with all flags. |

The full bound includes validation, indexing, selecting pairs, motion, temporary storage operations and cleanup. [SATDistinct.complete](../ATL/Complexity/SATDistinct.lean) characterizes a true flag by absence of an equal earlier subtree. The halt bit still means successful parsing. In particular a well-formed contradiction also reaches the successful exit.

[The recovery function](../ATL/Complexity/SATRepresentatives.lean) reads only flagged occurrences before expansion. It yields the same ordered closure after removing duplicates. The cost of this function is outside the bound above. The next bound covers one comparison during this expansion.

### Comparing generated entries

For an input with B bits and ℓ formula nodes, [expansion](../ATL/Complexity/SATVirtual.lean) produces at most 4ℓ descriptors. Each stores a representative address and one of four variants. A negation emits only the original. G and U emit the original, its negation, its strategic continuation and the negation of that continuation. Other nodes emit the original and its negation. [Stable selection](../ATL/Complexity/SATRetain.lean) yields exactly the ordered closure.

[SATEntryTest.call](../ATL/Complexity/SATEntryTest.lean) assumes a positive player count, valid descriptors, two persistent pins, clean work flags and a head in [0,B]. A fixed machine for each variant pair compares the emitted words in at most **84(B+5)⁵ + 8B² + 107B + 227** transitions. Both exits restore every cell and leave the head in [0,B]. The two fifth-degree contributions come from locating subtree ends. A generated mask is compared directly between the end of the tag and the first child mark. No variable-length prefix enters the finite control.

The [regression](../checks/SATEntryTest.lean) exercises all sixteen variant pairs, shared addresses, nested negations, an explicit continuation, a mask mismatch and both G and U. Run it with `lake env lean --run checks/SATEntryTest.lean`.

### Writing the ordered closure table

[SATCompileRows.complete](../ATL/Complexity/SATCompileRows.lean) starts at zero on any B-bit word. It halts within **2,112(B+5)⁷** deterministic single-tape transitions. An invalid word is rejected. A valid input finishes at −3 with the original classified tape and a separate four-bit row at each constructor. A true bit identifies a retained descriptor by its address and variant. The decision bit reports validity of the encoding, even for an unsatisfiable formula.

| Contribution | Bound | Included operations |
|---|---:|---|
| Initial classification | 91(B+5)⁷ | Parse, mark and identify original first occurrences. |
| Return to the end blank | B+4 | Cross the two auxiliary bits and all input cells. |
| One earlier group | 500(B+5)⁵ | Test selection, pin addresses, check legal variants, compare and restore. |
| One outer iteration | 2,020(B+5)⁶ | Visit up to B+1 groups per variant, restore the anchor, stamp four bits and move. |

The full clock adds the first two costs to at most B+1 outer iterations. The earlier group cost is already included in the outer bound. [SATStable.retained](../ATL/Complexity/SATStable.lean) identifies the stable filter with the ordered selection. [SATRowInterface](../ATL/Complexity/SATRowInterface.lean) proves the classified tape is recoverable and expansion yields exactly the encoded closure. It also proves a composition rule for a future solver on this tape. Reading rows or materializing full words in that solver requires its own clock.

Reproduce the exhaustive check through nine bits and the end-to-end runs with `lake env lean --run checks/SATCompileRows.lean`.

### Enumerating candidate masks

Let D be the number of ordered closure entries. [SATSpan.capacity](../ATL/Complexity/SATSpan.lean) and [SATEnumerate.capacity](../ATL/Complexity/SATEnumerate.lean) identify D with the available bits and give D ≤ 4B. [SATChoices](../ATL/Complexity/SATChoices.lean) and [SATMaskTypes.enumeration](../ATL/Complexity/SATMaskTypes.lean) prove list equality with the reference subsets. The first mask is empty. The last selects the full closure.

The head starts at −3. Each [increment](../ATL/Complexity/SATTableCounter.lean) takes exactly 2B+7 transitions including the return. The [loop](../ATL/Complexity/SATTableLoop.lean) visits all $2^D$ masks and restores zero on overflow. A consumer costing at most C(B) steps per mask, preserving the mask and returning to −3, adds at most $2^D C(B)$ steps. It can change the auxiliary track outside the counter interval. The current interface quantifies over arbitrary auxiliary contents.

[SATEnumerate.run](../ATL/Complexity/SATEnumerate.lean) charges at most $2112(B+5)^7 + 2^{4B}(C(B)+2B+9)$ transitions on raw input. This includes table construction and the loop transfers. The unconditional theorem uses C(B) = 0. Its halt bit still signals well-formedness. The local type construction below specializes the traversal with a bounded output prefix.

[Encoded rules](../ATL/Complexity/SATObligation.lean) test negation, disjunction, G and strong U. Atoms and X impose no local condition. Each rule requests at most four membership tests. An eager scan compares each request with at most D selected payloads. [SATCandidateTable.total](../ATL/Complexity/SATCandidateTable.lean) bounds all such word comparisons by $4D^2 2^D$. [SATMaskTypes.exact_types](../ATL/Complexity/SATMaskTypes.lean) proves exact list agreement with the reference local types. This count excludes decoding, bitwise comparison, motion, writing accepted rows and elimination.

Run `lake env lean --run checks/SATMaskTypes.lean` to compare intermediate masks, local labels and the two binary-input cycles.

### Constructing the local type vector

[SATBuildTypes.complete](../ATL/Complexity/SATBuildTypes.lean) proves a first halt within $2^{11B+36}$ deterministic single-tape transitions on every B-bit input. A malformed word is rejected. On successful parsing the head returns to −3 with a vector representing exactly the ordered list of local types. This is a preprocessing bound. A well-formed contradiction also parses successfully.

| Operation | Upper bound in transitions |
|---|---:|
| [Membership by emitted word](../ATL/Complexity/SATMembership.lean) | $501(B+5)^6$ |
| [Local consistency for one candidate](../ATL/Complexity/SATLocalFilter.lean) | $8400(B+5)^7$ |
| [Append after j prior candidates](../ATL/Complexity/SATTypeWriter.lean) | $2j+3$ |
| Counter and control transfers per candidate | $2B+9$ |

Membership is included in the local consistency bound. Let $K=2^{4B}$. The [combined budget](../ATL/Complexity/SATBuildTypes.lean) is $2112(B+5)^7 + K(8400(B+5)^7+2K+2B+12)$. It covers every candidate, including those rejected at an early occurrence. No tightness claim is made.

For an atom p, the closure is p followed by its negation. The masks 00, 01, 10 and 11 produce the bits 0110. The reference types include the row containing only the negation even though it omits the root. [SATTypeRead](../ATL/Complexity/SATTypeRead.lean) recovers accepted masks and their labels from the tape and B. That readout specifies the representation. A continuation must pay for its own access. Run `lake env lean --run checks/SATBuildTypes.lean` for the diagnostic.

### Fixed-slot elimination

[Functional elimination](../ATL/Complexity/SATIteration.lean) agrees with the reference survivors and Boolean decision on every positive signature. In a live vector v, the dense index of a live mask is the count of true bits strictly before its position. [SATLiveIndex](../ATL/Complexity/SATLiveIndex.lean) identifies that row and its decision. [SATLive.round](../ATL/Complexity/SATLive.lean) proves list equality with simultaneous pruning, including order. The physical controller takes a row machine as a parameter.

Write $r=2^D$ for the number of slots and C for an upper bound on one restoring row test. The following clocks count deterministic transitions.

| Operation | Upper bound |
|---|---:|
| Read or record at index j, returning to −3 | $2j+3$ |
| [One round](../ATL/Complexity/SATBankRound.lean), including commit | $Q(C)=r(C+4r+2B+15)+2r+3$ |
| [Pruning through stabilization](../ATL/Complexity/SATBankLoop.lean) | $(r+1)(Q(C)+2)$ |
| [Final acceptance](../ATL/Complexity/SATPruneMachine.lean) | $Q(2B+7)$ |

[Composition](../ATL/Complexity/SATPruneMachine.lean) includes the initial type vector clock and uses $r≤2^{4B}$. For a row bound $C(B)≤2^{c(B+2)^k}$, [SATPruneBound.clock](../ATL/Complexity/SATPruneBound.lean) gives $2^{7(c+20)(B+2)^{k+1}}$ for the combined machine. The theorem is conditional. The finite machines required by [SATLiveChecks](../ATL/Complexity/SATLiveChecks.lean) have yet to be constructed. They must work at every live row of every reachable vector with any proposed prefix of the appropriate length. The witness test is needed only if the next-state test passes.

Run `lake env lean --run checks/SATBankRound.lean` for controller and acceptance regressions. The reference computation supplies the survivor vectors in the acceptance examples.

### Encoded successor search

Let B be the bit length, n the number of players, D the closure length, m the number of distinct next slots and L the number of live children. The [slot filter](../ATL/Complexity/SATVoteSlots.lean) preserves first occurrence order. The [digit bound](../ATL/Complexity/SATVoteDigits.lean) uses $nm≤B$ to give $q=(2m+1)^n≤2^{2B}$ before any profile is discarded. With zero slots the sole profile requires a nonempty child list.

[Readback](../ATL/Complexity/SATVoteTape.lean) takes the tape and B. It recovers the player count, parent and old live bits. The [eager variant](../ATL/Complexity/SATVoteWork.lean) agrees with short-circuit search. Its [event count](../ATL/Complexity/SATVoteBound.lean) on a correctly sized vector is

$$2^D + q(1+3n+L(1+m)) ≤ 2^{6B}(3+7B).$$

The inequality assumes a positive signature. Charge one read per bank cell, one visit per profile, one digit, contribution and sign per player per profile, one visit per live child per profile and one examination per slot per such child. This schedule counts a sign once per player even if a functional implementation recomputes it. The measure omits arithmetic costs, list traversal, bit comparisons, closure expansion and tape movement.

For a prepared zero register of width $d=\operatorname{indexWidth}(q)$, [SATVoteCounter.run](../ATL/Complexity/SATVoteCounter.lean) gives $t+1≤2q(C+2d+5)$ transitions assuming a visitor costing at most C, including the padding check. The register returns to zero and the right strip contains the accumulated result. This theorem concerns a separate register layout. Integration requires an actual visitor and a proof of restoration on the pruning tape.

Run `lake env lean --run checks/SATVote.lean` for direct comparisons against selectChild and survivesNext.

### Restoring live child scans

For one fixed profile, let C bound a restoring visitor at a live child and let $r=2^D$ be the number of fixed slots. The [scan](../ATL/Complexity/SATChildAny.lean) starts at −3 with blank scratch. It visits all r slots, runs the visitor only on live ones and returns to −3 with both tracks restored. The [old-bit probe](../ATL/Complexity/SATChildConcrete.lean) costs $2j+3$ transitions at index j. The [rollback](../ATL/Complexity/SATChildRestore.lean) costs $2r+3$.

The [transition bounds](../ATL/Complexity/SATChildClock.lean) for a correctly sized vector are

$$Q(C)=r(C+4r+2B+15)+2r+3 ≤ 2^{8B+5}(C+1).$$

On a positive signature, charging one such scan for every profile gives $qQ(C)≤2^{10B+5}(C+1)$. This product excludes the external profile loop. The [one-profile theorem](../ATL/Complexity/SATChildSearch.lean) assumes a visitor for the given digits. A uniform machine still has to generate and retain the profile, decode the votes and implement that visitor.

[Paired queries](../ATL/Complexity/SATChildQueries.lean) compare membership at a valid descriptor in at most $2·501(B+5)^6$ transitions on positive signatures. The head begins and ends at the descriptor. Navigation from −3 is separate. A concrete comparison of the two root bits costs at most $2(2B+7)$ from −3. When there are no next slots, a live parent itself supplies a child, so the [shortcut](../ATL/Complexity/SATChildConcrete.lean) returns true in zero transitions given the empty-slot hypothesis. Detecting that hypothesis is separate.

Run `lake env lean --run checks/SATChild.lean` for the controller regression.

### Paired pruning controller

The [input conversion](../ATL/Complexity/SATPairInput.lean) maps ordinary bits onto the paired alphabet and restores the indexed vector at −3 after successful parsing. [SATPairDecision.onWord](../ATL/Complexity/SATPairDecision.lean) needs a row test only for the input that actually parsed. On parse failure its premise is vacuous. The [outer round](../ATL/Complexity/SATPairRound.lean) and [stabilization loop](../ATL/Complexity/SATPairLoop.lean) retain the bounds in [fixed-slot elimination](#fixed-slot-elimination). The finite control relabels symbols in each transition without a tape sweep.

For this earlier conditional route, supply two fixed machines and two budgets whose sum is bounded by $2^{a(B+2)^k}$. At every reachable live row, the first must decide survivesNext. After a successful first test, the second must decide all required eventuality witnesses. Both return to −3 with the exact original tape. [SATPairChecks.sufficient](../ATL/Complexity/SATPairChecks.lean) then yields membership in EXPTIME.

For the concrete [slot-free instance](../ATL/Complexity/SATPairFragment.lean), an until claim or a negated always claim would force a next slot through closure. Hence the witness condition is vacuous. The sole profile accepts exactly when a live child exists, and the current parent supplies one. The row test uses a full child scan with cost $Q(0)$ evaluated at $r=2^{4B}$. The theorem assumes the parsed formula has no next slots. The machine does not enforce that restriction on other well-formed words.

Run `lake env lean --run checks/SATPair.lean` for the nested and binary examples.

### Signed matching sweeps

The [site theorem](../ATL/Complexity/SATSlotSite.lean) locates the coalition at source offset 3. For n players an explicit X at i has operand at $i+3+n$. A continuation generated at G or U has its operand at i. The [coverage proof](../ATL/Complexity/SATSlotCoverage.lean) connects the retained words with the distinct slots, including duplicates removed by the compiler.

The [machine](../ATL/Complexity/SATSlotMatch.lean) starts at −3, scans marked constructors once for explicit requests and once for generated continuations, and returns to −3 with both tracks unchanged. An individual pass may stop at its first failure. On typed masks and a positive signature, if each guard costs at most C transitions and restores the pair at its descriptor, the total is bounded by

$$16800(B+5)^7+4BC.$$

This includes navigation and label lookups. [SATSlotScan.call](../ATL/Complexity/SATSlotScan.lean) plugs the visitor into the live scan on reachable vectors. The contract still requires guard programs implementing the supplied signed profile.

With one distinct slot the [strongest profile](../ATL/Complexity/SATSingleVote.lean) permits two constant true guards. [SATSingleNext.clock](../ATL/Complexity/SATSingleNext.lean) bounds the full next test by $2^{15B+41}$ transitions. This covers generated continuations for the one-step condition. For the [binary decision](../ATL/Complexity/SATSingleDecision.lean), every successful parse must additionally have no eventuality claim in its closure. The resulting bound is $2^{287(B+2)^2}$. The theorem assumes the fragment restriction and does not check it at runtime.

Run `lake env lean --run checks/SATSingle.lean` for the binary and visitor regressions.

### Slot indices and a common coalition

Write B for the input length and m for the number of distinct next slots. [SATRankIndex.index](../ATL/Complexity/SATRankIndex.lean) proves that a retained request at address i has index equal to the number of earlier addresses carrying a retained next word. The count excludes i itself. [SATRankPrevious.call](../ATL/Complexity/SATRankPrevious.lean) uses one fixed machine to move to the preceding slot or to −3 if exhausted.

For a fixed k, the [restoring comparison](../ATL/Complexity/SATRankGuard.lean) takes at most $(k+1)16801(B+5)^7$ transitions for equality or a lower threshold. A pin on the child track preserves the source while the parent track is scanned. Both rows and the original head are restored.

For a shared nonempty proper coalition and positive m, [SATCommonPairs.all_pairs](../ATL/Complexity/SATCommonPairs.lean) replaces all digit profiles by $m^2$ ordered pairs. [SATCommonGuard.call](../ATL/Complexity/SATCommonGuard.lean) implements a pair using equality tests against two constants. The [clock](../ATL/Complexity/SATCommonClock.lean) bounds each live child scan by $2^{16B+m+47}$ transitions and the complete next test by $2^{(3m+47)(B+2)}$.

When the closure also contains no eventuality claim, [SATCommonDecision.exponential](../ATL/Complexity/SATCommonDecision.lean) bounds the full binary decision by $2^{7(3m+67)(B+2)^2}$. The theorem also covers parse failure. The number of players can vary. The machine is constructed for a fixed m, and the theorem assumes every successful parse meets the fragment conditions. It does not recognize the fragment or supply one machine for arbitrary m.

Run `lake env lean --run checks/SATRank.lean` for the index, pair and boundary checks.

### Variable registers

Let B be the encoded input length. The target k is a unary position on the child tape. [Equality](../ATL/Complexity/SATRegisterEqual.lean) at source i tests its chronological rank against k in at most $17000(B+5)^8$ transitions, restoring the target, both rows and i. [Lookup](../ATL/Complexity/SATRegisterFind.lean) starts at −3, moves to the requested slot on success and returns to −3 if there is no such slot. [Ownership](../ATL/Complexity/SATRegisterOwner.lean) interprets the same register as a player index for a different call. For a valid player it reads the bit at $i+3+k$ and restores i.

The [clock lemmas](../ATL/Complexity/SATRegisterClock.lean) give the following bounds for a visitor of cost at most C.

| Operation | Transition bound |
|---|---|
| Lookup | $34003(B+5)^9$ |
| Player bit | $16(B+5)^2$ |
| All players at one slot | $60(B+5)^3+(B+1)C$ |
| All retained slots | $34020(B+5)^{10}+(B+1)C$ |
| Every coalition nonempty and proper | $52000(B+5)^{10}$ |

The [last test](../ATL/Complexity/SATRegisterTeams.lean) returns to −3 on either answer. It accepts zero slots by vacuity. The pair construction separately needs positive slot count and a single shared coalition. Run `lake env lean --run checks/SATRegister.lean` for the register and traversal cases.

### Coalition agreement and bounded dispatch

For input length B, [SATSameTeam.spec](../ATL/Complexity/SATSameTeam.lean) identifies agreement at every player with equality of every pair of owner vectors. [SATCommonCheck.row](../ATL/Complexity/SATCommonCheck.lean) also checks existence of a retained slot and nonempty proper membership. It restores the live row and the head at −3. The [structural clock](../ATL/Complexity/SATCommonCheckClock.lean) is at most $137000(B+5)^{10}$ transitions for arbitrary slot counts.

For a fixed ceiling L, [SATSlotCount](../ATL/Complexity/SATSlotCount.lean) recognizes exactly k+1 slots by comparing the rank of the last retained request with k. [SATBoundedPairs.call](../ATL/Complexity/SATBoundedPairs.lean) returns the conjunction of structural eligibility, slot count at most L and the semantic next test on a reachable live row. Out-of-range rejection cannot establish unsatisfiability.

The [row clock](../ATL/Complexity/SATBoundedClock.lean) includes all count probes and is bounded by $2^{(5L+50)(B+2)}$. For words whose successful parses satisfy the structural condition and ceiling and have no eventuality claims, [SATBoundedDecision.exponential](../ATL/Complexity/SATBoundedDecision.lean) proves the correct first halt within $2^{7(5L+70)(B+2)^2}$ transitions. Invalid words are covered by the parse condition. Choosing L separately for each input would change the machine and does not prove a uniform time bound.

### Uniform common coalition decision

[SATUniformCommon.exponential](../ATL/Complexity/SATUniformCommon.lean) proves a first halt for one fixed binary machine within $2^{336(B+2)^2}$ transitions, where B is the input length. On every successful parse, the theorem assumes a positive number of retained next slots, a shared nonempty proper coalition and no eventuality claim in the closure. Parse failures are rejected. The theorem leaves the answer unspecified on valid inputs outside this domain.

The [pair visitor](../ATL/Complexity/SATMatrixPair.lean) compares each retained rank with the register selected by the sign. Both registers survive every trial and the final child rollback. The [nested loops](../ATL/Complexity/SATMatrixNext.lean) start at zero and stop on the first missing slot or failed test. Their result agrees with the semantic next condition by the ordered-pair theorem.

| Stage | Transition bound |
|---|---|
| Match visitor including one additional tick | $2^{10B+48}$ |
| Live-child search for a pair | $2^{18B+53}$ |
| One universal loop with visitor cost C | $2^{10B+48}+(B+1)C$ |
| Both loops including all searches | $2^{28(B+2)}$ |

The [clock proof](../ATL/Complexity/SATMatrixClock.lean) includes register setup, probes, increments and cleanup. [Binary composition](../ATL/Complexity/SATMatrixDecision.lean) also charges parsing, type construction, pruning to stability and root readout. Run `lake env lean --run checks/SATMatrix.lean` for the sign, restoration and binary regressions.

### Physical profile enumeration

Write n for the number of players, m for the number of retained slots and B for the encoded input length. [SATProfileBuild.call](../ATL/Complexity/SATProfileBuild.lean) takes unary arguments n and 2m. It builds n fields of 2m unary bits with a separator before each field and one at the end. The body occupies $n(2m+1)+1$ cells, at most $2B+1$ on a successful parse. Player zero is least significant. From the separator of a field holding d, [read and return](../ATL/Complexity/SATProfileRead.lean) take d+2 transitions each.

A [carry](../ATL/Complexity/SATProfileCounter.lean) costs at most $2n(2m+1)+5$ transitions. The last carry restores zero. [SATProfileLoop.call](../ATL/Complexity/SATProfileLoop.lean) stops at the first rejection or after the final profile. It erases the workspace on both exits and restores both size arguments, the head and the context. For a restoring visitor costing at most C, [SATProfileClock.total](../ATL/Complexity/SATProfileClock.lean) bounds construction, iteration and erasure by

$$110(B+5)^3 + 2^{2B}(C+4B+7).$$

[SATProfileNext.call](../ATL/Complexity/SATProfileNext.lean) uses the original legal decoding. [SATProfileSearch.call](../ATL/Complexity/SATProfileSearch.lean) instead assigns positive votes to digits below m and negative votes to the next m digits. The spare digit repeats negative slot zero when m is positive. [Universal equivalence](../ATL/Complexity/SATProfileDirect.lean) justifies the substitution. For m equal to zero there is one profile and the test checks whether a candidate child exists.

Both calls assume a visitor and prepared unary arguments. The clock excludes producing those arguments from the encoded input. Run `lake env lean --run checks/SATProfile.lean` for the physical and semantic regressions.

### Derived sizes and physical vote guards

[SATSizePrepare.build](../ATL/Complexity/SATSizePrepare.lean) starts at −3 on prepared rows with blank auxiliary tracks. A header probe appends one unit per player. A restoring rank search appends two units per retained request. The controller reaches the profile guard at zero, even when the first slot probe fails. [SATSizeNext.nextTest](../ATL/Complexity/SATSizeNext.lean) invokes the profile loop and restores the original row, blank tracks and head on either answer. With B input bits and visitor budget C, [SATSizeClock.bound](../ATL/Complexity/SATSizeClock.lean) gives

$$68300(B+5)^{10}+2^{2B}(C+4B+7).$$

For player a and m slots, the separator address is $1+a(2m+1)$. The [digit query](../ATL/Complexity/SATDigitQuery.lean) inspects the two cells straddling a threshold in this field. The positive target j uses threshold j. The negative target uses m+j and also accepts digit 2m when j is zero. Sign is determined by comparison with m.

[SATGuardContract.semantic](../ATL/Complexity/SATGuardContract.lean) proves that either signed test returns the corresponding obligation on a prepared board within $1000(B+5)^4$ transitions. The board contains the profile digits, width, slot count, rank, an initial player index of zero and the coalition mask beginning at cell three. Every test restores the board. The result applies to direct signed profiles, whose universal search was proved equivalent to the legal search.

The visitor cost C still includes constructing that board, moving between the marked source and the guard origin, and completing the live-child scan. Run `lake env lean --run checks/SATGuard.lean` for the separate setup and guard tests.

### General next test

[SATAdapterGuard.call](../ATL/Complexity/SATAdapterGuard.lean) starts at the active request. Backward traversal counts the earlier retained requests and a second pass counts the whole table. The owner bits start at cell three. The machine returns to the same address with both rows and the profile unchanged. Including preparation and erasure, a guard costs at most $40000(B+5)^8$ transitions.

[SATAdapterScan.call](../ATL/Complexity/SATAdapterScan.lean) searches live children for one profile. If there are no slots, the parent already witnesses a nonempty bank. Otherwise the two signed sweeps plus one transition cost at most $137000(B+5)^{10}$ per matching test. The complete bank scan fits in $2^{18B+53}$ transitions. Returning to the digit strip and entering the scan cost seven additional moves in total, apart from the slot existence probe.

[SATAdapterClock.bound](../ATL/Complexity/SATAdapterClock.lean) combines the visitor bound with size extraction, enumeration and cleanup. The resulting next test takes at most $2^{30(B+2)}$ transitions per live row. It handles arbitrary coalitions even when the closure contains eventuality claims.

For a parsed input with no eventuality claim in its closure, the witness conjunct in the elimination test is vacuous. [SATAdapterDecision.exponential](../ATL/Complexity/SATAdapterDecision.lean) proves first halt and the correct answer within $2^{350(B+2)^2}$ transitions, including rejection of malformed words. This is a promise on parsed inputs. The machine has no obligation to detect a violation of the promise. Run `lake env lean --run checks/SATAdapter.lean` for the regression.

### Witness layers

[SATWitnessDirections.covers](../ATL/Complexity/SATWitnessDirections.lean) characterizes the signed profiles selected by the digit filter. The spare digit may duplicate a direction. Existence and universal tests are unchanged. With no slots the filter is empty. A typed pending row always has a retained continuation and a triggered direction, so the universal test cannot succeed vacuously in that case.

For $r$ live rows, [SATWitnessLayers.buffers](../ATL/Complexity/SATWitnessLayers.lean) starts with two false words of length $r$. Each pass computes a fresh word from the previous one. At height $r$ the bit agrees with finite witness existence. [SATWitnessPass.noGoal](../ATL/Complexity/SATWitnessPass.lean) rules out acceptance at every height when no row contains the goal.

For one eventuality and $m$ retained slots over $n$ players, the rectangular schedule allows $r^2(2m+1)^n$ profile visits. [SATWitnessClock.bound](../ATL/Complexity/SATWitnessClock.lean) bounds the sum of the guard and child-scan budgets over these visits by $2^{28B+54}$ transitions for $B$ input bits and positive player count. The guard starts at the active continuation. The child scan starts at the row delimiter with the previous layer already scattered. This estimate excludes the movements between these interfaces, profile control, layer storage, addressing and elimination.

### Physical witness cell

[SATDirectionCell.call](../ATL/Complexity/SATDirectionCell.lean) starts at an occurrence of the until or always formula for the chosen eventuality. It assumes a reachable original live bank, its current row and a prepared child bank containing the scattered previous witness bits. Local reads use the original parent mask. The source tag determines the sign. A reverse lookup finds the retained continuation, and a separate track holds its signed address for every profile. The controller restores the entire input tape and exits at the delimiter on either answer.

For an input of $B$ bits, [SATDirectionClock.bound](../ATL/Complexity/SATDirectionClock.lean) gives $2^{20B+55}$ transitions per cell including setup, profile visits and cleanup. [SATDirectionLayer.call](../ATL/Complexity/SATDirectionLayer.lean) identifies its answer with layer $h+1$ when the prepared bits come from layer $h$. The sum of the cell budgets over $r$ rows and $r$ layers for one eventuality is at most $2^{28B+55}$. This includes the movement between the signed guard and child search omitted from the earlier estimate. It excludes preparing the bank, moving to the source before each call, writing answers, iterating layers and consulting the final table.

### Full binary decision

[SATFullDecision.membership](../ATL/Complexity/SATFullDecision.lean) proves `InEXPTIME SATInput.language`. For each word of length $B$, the same deterministic machine first halts by $2^{364(B+2)^2}$ transitions and accepts exactly the canonical encodings of formulas satisfiable in a finite CGS. The formula word supplies its player and atom counts in unary and explicitly records each coalition mask. Malformed words and zero-player inputs are rejected.

| Component | Checked guarantee |
|---|---|
| [Layer sweep](../ATL/Complexity/SATLayerSweep.lean) | Each mask uses the original liveness bit and the previous witness layer. Both processed prefixes advance together. |
| [Stationary round](../ATL/Complexity/SATLayerLoop.lean) | With $r$ live rows, at most $r+1$ rounds suffice, including the equality check. |
| [Witness query](../ATL/Complexity/SATLayerClock.lean) | At most $2^{28B+59}$ transitions. The caller's cursor selects the output bit. The tape and temporal-source position are restored. |
| [Full row](../ATL/Complexity/SATFullRow.lean) | At most $2^{32(B+2)}$ transitions. After a successful next test, inspect the source positions in reverse order and check each requested witness. |
| [Pruning and acceptance](../ATL/Complexity/SATFullDecision.lean) | Charge parsing, type enumeration, every elimination round including equality, and the final root check. The [pruning bound](../ATL/Complexity/SATPruneBound.lean) gives coefficient $7(32+20)=364$. |

[Coverage of claims](../ATL/Complexity/SATFullClaims.lean) uses the preorder expansion of the closure. A negative always claim may come from the single negation added at the always occurrence. Repeated occurrences can cause repeated witness queries. The clock allows a full recomputation at each occurrence and each live parent. All alphabets and control sizes are fixed independently of the input. The large constants in this bound are proof estimates.

[WLWW06](../BIBLIOGRAPHY.md#wlww06), Lemmas 4.7–4.9, gives the witness, correctness and time arguments behind this route. The formal theorem uses the project's finite CGSs and counts transitions on the encoded word. The paper states its problems using ATSs and measures formula size. The coefficient above belongs to the Lean implementation. [The complete reduction](machine-choice.md#complete-supplied-sat-reduction) gives the matching lower bound. An exact cross-semantics comparison and the time costs of other signature transfers remain separate.

Run `lake env lean --run checks/SATFull.lean` for the binary regression. It checks final cells against the semantic elimination result on the valid fixtures and includes malformed words. The finite fixture array and test timeout are external to the theorem.

## Signature boundaries

| Input | Membership route under positive-player CGS semantics |
|---|---|
| Fixed | Specialize elimination, or use the fixed-player automaton construction. |
| Supplied | [Verified EXPTIME membership](../ATL/Complexity/SATFullDecision.lean) with the actual supplied signature. |
| Tight | [Verified EXPTIME membership](../ATL/Complexity/TightDecision.lean). [Compute the support and reindex](../ATL/Satisfiability/Tight.lean). Empty support gives no positive tight model and the decision returns false. |
| General | [Verified EXPTIME membership](../ATL/Complexity/GeneralDecision.lean). One fresh player beyond the support suffices. The [implemented writer](../ATL/Encoding/SignatureWords.lean) keeps unused positions and adds one fresh player, which gives the same answer. A model over the support expands by a dummy. For a strict extension bundle the outsiders' moves using [GS09 Thm. 2.24](../BIBLIOGRAPHY.md#gs09). With empty support any positive carrier is already a strict extension. |

For a supplied signature with many unmentioned players, the same bundling principle can compress a strict extension before expanding masks if the source encoding lists only names. The formula transformer need not construct the witness game. In the tight case, silently adding a player can change the answer. The [zero-player counterexample](audit-2026-12-13.md#signature-agreement-and-counterexample) concerns generic models versus finite tables. The [finite-model transfer](../ATL/Completeness/FiniteModel.lean#L43) requires positive player count and a base atom. The empty coalition is legal with any positive carrier.
