# Complexity foundations after the four reviews

[Roadmap](../ROADMAP.md) · [Earlier candidate libraries](mechanization-review.md) · [Circuit comparison](machine-reductions.md)

**Working decision.** The deterministic decision model is now formalized independently of the ATL semantic modules. Use a local computation argument for both hardness results. Keep the external machine-to-circuit solution as a comparison. This selects a proof strategy for planning. No external code was incorporated. Both ATL complexity classifications remain open.

## Dependency and reuse audit

The ATL snapshot [265cbf3](https://github.com/david-arruga/atl-lean-formalization/tree/265cbf33bcfa6c3b0aeaf8f252b9d8f85937de83) uses Lean 4.33.1 with no mathlib dependency. The three projects inspected below target Lean 4.30.0 and the same mathlib revision c5ea00351c28e24afc9f0f84379aa41082b1188f, directly or via the lockfile. A source comparison is possible without changing the environment of any current ATL proof.

The table reports static inspection of project-local imports at the linked commits, including p-complement when imported by classical-complexity. For each row start with the listed modules, follow their local import lines, count each distinct source once and inspect the explicit axiom declarations in those files. Exclude Lean and mathlib sources from these counts. A module can expose a declaration that no selected proof actually uses.

| Roots inspected | Files | Explicit axiom declarations | Interpretation |
|---|---:|---:|---|
| [Lax434930](https://github.com/EdouardBonnet/classical-complexity/blob/557e11e3eac8a60b14421d316444ef7878fb6b09/concepts/Lax434930.lean) | 16 | 11 | The aggregate imports include [P_ne_NP](https://github.com/EdouardBonnet/classical-complexity/blob/557e11e3eac8a60b14421d316444ef7878fb6b09/concepts/Lax434930/PVersusNP.lean#L20), explicitly presented as an open question. Never use it as evidence. |
| [PolynomialTime](https://github.com/EdouardBonnet/classical-complexity/blob/557e11e3eac8a60b14421d316444ef7878fb6b09/concepts/Lax434930/PolynomialTime.lean), [ExponentialTime](https://github.com/EdouardBonnet/classical-complexity/blob/557e11e3eac8a60b14421d316444ef7878fb6b09/concepts/Lax434930/ExponentialTime.lean), [LogarithmicSpace](https://github.com/EdouardBonnet/classical-complexity/blob/557e11e3eac8a60b14421d316444ef7878fb6b09/concepts/Lax434930/LogarithmicSpace.lean) | 7 | 0 | These definitions are useful for comparing the intended classes. Their import paths avoid the conjecture. |
| [Lax554803Proofs.ModelEquivalence](https://github.com/EdouardBonnet/p-complement/blob/289e82d4351fe8c710add0dcbffd0290f016994e/proofs/Lax554803Proofs/ModelEquivalence.lean) | 17 | 4 | The concepts package contains statements as axioms. The proofs package also exposes a separate direct equality, singleTapeP_eq_P_closed. |
| [TapeToStack](https://github.com/EdouardBonnet/p-complement/blob/289e82d4351fe8c710add0dcbffd0290f016994e/proofs/Lax554803Proofs/TapeToStack.lean) and [StackToTape](https://github.com/EdouardBonnet/p-complement/blob/289e82d4351fe8c710add0dcbffd0290f016994e/proofs/Lax554803Proofs/StackToTape.lean) | 11 | 0 | These supply the two inclusions used by that direct equality. The authors report a separate [audit](https://github.com/EdouardBonnet/p-complement/blob/289e82d4351fe8c710add0dcbffd0290f016994e/AUDIT.md). |
| [GroupWL.Complexity](https://github.com/positivesemidefinite/group-wl-exptime/blob/4864ce1a56e99f252af44c1af483718078da702b/formalization/GroupWL/Complexity.lean), [MachineCircuit](https://github.com/positivesemidefinite/group-wl-exptime/blob/4864ce1a56e99f252af44c1af483718078da702b/formalization/GroupWL/MachineCircuit.lean) and [CompilerAssembly](https://github.com/positivesemidefinite/group-wl-exptime/blob/4864ce1a56e99f252af44c1af483718078da702b/formalization/GroupWL/MachinePrograms/CompilerAssembly.lean) | 48 | 0 | The project has its own [transitive axiom check](https://github.com/positivesemidefinite/group-wl-exptime/blob/4864ce1a56e99f252af44c1af483718078da702b/formalization/GroupWL/AllAxioms.lean), imported by [Certificate](https://github.com/positivesemidefinite/group-wl-exptime/blob/4864ce1a56e99f252af44c1af483718078da702b/formalization/Certificate.lean). |

These are overlapping import sets. The inspected files had no literal proof placeholders or native-decision shortcuts in the source scan. This does **not** certify the transitive axiom dependencies of any external declaration. No compatible clean build or kernel replay of these external repositories was performed in this review. A future adapter needs a pinned build, exact type checks, replay and Lean's transitive axiom report for every theorem used. Compare the output with the [existing trust baseline](audit-2026-12-13.md#scope-and-evidence). Do not infer either dependence on a conjecture or freedom from extra axioms from import counts.

**Licensing.** The inspected [p-complement license](https://github.com/EdouardBonnet/p-complement/blob/289e82d4351fe8c710add0dcbffd0290f016994e/LICENSE) and [classical-complexity license](https://github.com/EdouardBonnet/classical-complexity/blob/557e11e3eac8a60b14421d316444ef7878fb6b09/LICENSE) are Apache-2.0. No repository license file was located for the pinned GroupWL snapshot or this ATL snapshot. The [GitHub licensing guide](https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/customizing-your-repository/licensing-a-repository) distinguishes public visibility from a grant of reuse rights. Keep GroupWL as a cited reference. The ATL owner's license choice remains outstanding. This review grants no new rights.

## Common machine interface

[Machine](../ATL/Complexity/Machine.lean) and [Decision](../ATL/Complexity/Decision.lean) use a deterministic one-tape machine with a finite alphabet, a separate blank, two input symbols, a two-way tape and a finite control. One tick reads a cell, writes a symbol and moves at most one position. One machine and its resource constants are fixed before quantifying over the input. The empty word starts with the head on blank. Accept and reject are absorbing halting controls. Time to first halt remains the decision measure.

- P and EXPTIME are classes of binary languages with total deciders bounded respectively by a polynomial or two raised to a polynomial in word length.
- For P-hardness use [deterministic transducers](transducers.md) with a read-only input, a separate write-only output, and logarithmic work space. Use endmarkers on the input, count all work cells visited and allow only forward emission on the output. Require halting on every input. Repeating an internal configuration would cause a loop because output cannot be read. The [configuration count](../ATL/Complexity/ConfigurationBound.lean) proves polynomial bounds on time and output length for total logarithmic-space maps. For EXPTIME-hardness use total polynomial-time many-one maps. Prove correctness for all source words.
- Parsing, serialization, resource bounds, composition of reductions and the connection from a costed implementation to actual machine steps are mathematical obligations. Any alternate model must have the needed simulations with resource bounds. A computable map by itself is insufficient.
- For the two lower bounds below the original decider can be the machine from the class definition. This avoids an additional assumption about a pre-existing hard source language. It does not remove the need to prove the resources of the reduction writers.

### Verified time semantics

A configuration has a finite control, an integer head position and a tape indexed by integers. The initial head is at zero. The word occupies exactly the positions from zero through its length minus one. The blank, the two input symbols and finitely many work symbols are disjoint constructors. The transition can inspect only the control and the scanned symbol. Although the tape is represented by a function, every execution from an input has finite support at every finite time by `initialTape_blank` and `tape_outside`.

The observation is `none` while the machine runs and `some b` once it halts. A control may halt immediately. The theorem `observe_iff` identifies an observation at time t with a first halt at some time at most t. The proof uses persistence of the full configuration and induction on t. Both the first time and the returned bit are unique. In particular a machine that never stops fails the decision requirement even for the empty language.

`DTime T L` quantifies over one machine before all binary inputs. `InP` uses budgets $(n+2)^k$ and `InEXPTIME` uses $2^{(n+2)^k}$ for a fixed natural k. The shift covers constant overhead at length zero. The two `of_bound` lemmas absorb fixed coefficients, using $c ≤ 2^c ≤ (n+2)^c$. These definitions fix the machine convention for this project. A change to a different machine model needs an appropriate simulation.

Changing each final answer to its opposite preserves every tick, including the first halting time. This proves complement closure at the same budget. For SAT-024, complement is taken on **all** words. An invalid word lies in the complement of SAT, while the validity language rejects it. The [total writer](../ATL/Encoding/Validity.lean) handles this distinction. The [direct validity proof](#finite-validity) uses canonical reduction outputs and a guarded solver. The generic repair function retains its separate time question.

The [audit examples](../Audit.lean) include a one-tick decision for words beginning with 1, an initially halted machine and an endless rightward walk. The head displacement and untouched-tape theorems are prerequisites for the simulation below.

The [one-tape input prefix](decision-prefix.md) now applies these conventions directly. The composition rule adds the live ticks of the selected branches. Rejection can end a run before allocation. The [decision record](research-decisions.md) explains how this work relates to MC-005 and MC-006.

## One local computation lemma

The proof of [CKS81 Thm. 3.4](../BIBLIOGRAPHY.md#cks81) reasons backwards from a claim about a cell at a time. Its representation uses a four-symbol neighborhood. The following project adaptation stores the control on the scanned cell, so a triple suffices. The construction is independent of the external circuit code. It specializes the local-checking idea directly to the two target languages.

### Verified integer tape

[Local](../ATL/Complexity/Local.lean) represents the configuration by an integer-indexed row. Each cell carries its symbol and, only at the head, the control. The map is injective and its image consists exactly of legal rows. A local step writes at the center if scanned. It looks for a rightward arrival from the left, a stationary control in the center or a leftward arrival from the right. Only malformed rows can give conflicting arrivals. A halted control stays in place without changing the symbol.

For example, if the machine writes a mark on the first input bit and moves right, position zero keeps the mark and loses the control. Position one gains the new control and keeps its old symbol, including when that symbol is blank. The two positions use the same old row. The theorem `update_row` proves equality of the entire new row with the encoding of one tick. Induction gives `evolution_eq` for every time, including after a halt.

[CellClaim](../ATL/Complexity/CellClaim.lean) defines the backward recurrence independently of the shape of the tape. A layout supplies two neighbour maps and an initial row. For any sequence of rows satisfying the forward equation, `Layout.claim_iff` proves the backward claim exactly when the specified cell has the claimed value. The proof uses the actual triple as witness and induction to exclude any other triple. On the integer line, `line_reports_firstHalt` equates a report of bit b at time t with first halting with b by t. A running control yields neither report. For a time-bounded decider, `DecidesWithin.local_accepts` and `local_rejects` recover membership and nonmembership at every deadline at least as large as the budget.

### Verified finite boundary

Fix an input of length n and an integer horizon H ≥ n. The [circle](../ATL/Complexity/Circular.lean) has width W = 4(H+1). The simulation holds for arbitrary machines through time H, including H = 0 on empty input. To decide a language choose H at least the decision bound. Start at position zero, place the word at positions 0 through n−1 and fill the rest with blanks. A cell carries a symbol and optionally the current control. On legal configurations exactly one cell carries control.

The [finite simulation](../ATL/Complexity/FiniteTape.lean) uses signed representatives from −W/2 through W/2−1. For example, with H = 3 and W = 16, moving left from address 0 reaches address 15, which represents −1. Moving right returns to 0. The break in signed coordinates occurs between addresses 7 and 8. Both lie outside the interval [−3,3].

For a general H, the head remains within [−H,H] for all ticks through H. Every position outside that interval stays blank and unmarked by `outside_blank`. The two neighbour lemmas show that a circular neighbour either has the expected integer coordinate or both coordinates lie outside the interval. Thus each local update sees exactly the same triple of **values** on the two tapes. The induction in `circularRun_eq` proves agreement at every address. The theorem `circularRun_control` identifies the unique head as the residue of the integer head.

The restriction on time matters. In [CircularRegression](../Audit.lean), an endless rightward walk on an empty width-four circle returns to address zero after four ticks. The integer head is then at position four. This example lies outside the guarantee H = 0.

Write $V(t,i,a)$ for the assertion that position i at time t has cell value a. At time zero use the explicit initial row. For positive t use the equivalence

$$
V(t,i,a)\ \longleftrightarrow\
\bigvee_{R(b_{-1},b_0,b_1)=a}
\bigwedge_{j=-1}^{1} V(t-1,(i+j)\bmod W,b_j).
$$

The theorem `circle_line_claim` transfers this recurrence. At any time t ≤ H, `circle_reports_firstHalt` equates a report of bit b with first halting with b by t. The two deadline theorems recover membership and nonmembership. A running control yields neither report.

[Clock](../ATL/Complexity/Clock.lean) instantiates the result twice. For an explicit budget B, write m = max(1,n,B). The least d with $2^d > m$ gives $H=2^d-1$ and $W=2^{d+2}≤8m$. For a budget at most $2^e$, taking d = e+n+2 suffices. The resulting addresses use d+2 bits. The lemmas `explicit_reports` and `exponential_reports` prove the decision equivalences. The costs of generating the two reductions remain open.

## Polynomial time to explicit model checking

Take an explicit integer polynomial majorant for the given time bound, for example $c(n+2)^r$ with fixed positive integers c and r. For this polynomial time bound choose the smallest d with $2^d$ strictly larger than the maximum of the bound, n and 1. Then d is logarithmic and both H and W are polynomial. The [two-player game](../ATL/Complexity/ClaimGame.lean) realizes the recurrence. The game depends on the input. Its query is fixed.

1. An OR root chooses the position and an accepting cell value at time H.
2. At a positive-time claim, OR chooses a triple yielding its asserted value. A separate AND vertex challenges one of the three predecessor claims. A claim with no available triple goes to Lose.
3. At time zero send a correct initial claim to Win and a false one to Lose. Both sinks loop. From every positive-time claim, two moves suffice to decrease the time or enter a sink. The AND vertices have exactly three choices.
4. The player controlling a vertex chooses its outgoing edge. The other player has one move. Mark only Win by p. By induction on t, player 0 can force eventual p at a claim exactly when V holds. Use the same query ⟨⟨{0}⟩⟩F p on every output, expanding F with p as its base atom.

### Verified semantic reduction

The construction uses equal menu shapes for claims at all times. At time zero every choice performs the same initial test. At positive time a wrong local output goes straight to Lose. At the root a proposal carries a position, symbol and control. A nonaccepting control also goes to Lose. Thus even a machine without accepting controls defines a total game. Only the owner has a nontrivial choice at any state. A challenge stores the chosen triple and the predecessor time, so the challenger cannot substitute a different triple.

A claim at t has rank 2t+1. A challenge with stored predecessor time t has rank 2t+2. The root has rank 2H+2 and both sinks have rank zero. Every nonsink step lowers rank. The theorem `sink_by_deadline` applies to every outcome, regardless of strategy. It bounds the time to **either** sink.

[ClaimTruth](../ATL/Complexity/ClaimTruth.lean) unfolds the existing strong-until semantics. Least-fixed-point induction excludes Lose despite its self-loop. At a challenge the predecessor condition requires all three premises. At a claim a single triple must satisfy the local rule and survive every challenge. Induction on time gives `wins_claim` for every cell value, including false claims. For example, on a stopped blank tape a triple can predict the center correctly while reporting a spurious 1 on the left. The left challenge defeats that proposal. See [ClaimRegression](../Audit.lean).

The root therefore satisfies the same formula ⟨⟨{0}⟩⟩F p exactly when the machine reports acceptance by H. The theorem `of_inP` chooses a machine and exponent once per language and quantifies over all words. Its model uses bounded indices and typed choices. It also proves the turn-based condition and the clock width bound. The [numbering proof](claim-numbering.md) transports this result to a finite table and the binary decision language.

### Verified representation and space proof

[ChallengeBlock.writer](../ATL/Complexity/ChallengeBlock.lean) supplies the exact [transducer and work-space proof](transducers.md#complete-reduction) required by [hard_of_writer](../ATL/Complexity/ClaimSpace.lean). This proves MC-007 directly from a decider witnessing membership in P. The [alternating graph proof](reduction-sources.md#fixed-formula-model-checking) and [compact circuit proof](machine-reductions.md#mc-007-via-the-same-semantic-compiler) are independent alternatives.

## Exponential time to finite serial satisfiability

For a time bound $2^{p(n)}$ with a fixed nonnegative integer polynomial majorant in the exponent, use $d=p(n)+n+2$. The width in **bits** is polynomial. The graph itself must stay implicit in the formula. Use d time bits, d+2 position bits, a one-hot cell alphabet, and three tag atoms for the offsets −1, 0 and 1. The source formula uses Boolean connectives, AX and AG, with EX expanded by Boolean duality.

At the root require time H and an accepting cell value, leaving the position free. Under AG require exactly one cell value and the following rules.

- At zero time require the exact initial symbol and head annotation for the current address. Specify each input index and an otherwise-blank clause, with a special head-at-zero case covering empty input. No successor restriction is needed at zero.
- At positive time require that every successor has time one less. For each tag j require that every successor with that tag has position $i+j$ modulo W. Bit clauses compare a Boolean predicate on the parent with the required bit under AX at the child.
- For each asserted value a require one disjunction over triples producing a. Inside each disjunct require all three existential children $EX(\mathrm{tag}_j\land\mathrm{value}_{b_j})$. A disjunction with no alternatives means false. All these conditions on predecessors are guarded by positive time.

A decrement flips a bit precisely when all lower bits are zero. An increment uses all lower bits one. Emit each implication for a bit and its negation, with the appropriate tag in the AX consequent. This checks all bits of the same existentially selected child. The offset zero copies the position. The parent chooses **one** triple before checking the three children. Reversing this quantifier order could mix inconsistent triples.

**Forward.** Use [the product graph](../ATL/Complexity/HardGraph.lean) of time, address and incoming tag. Label each vertex by the deterministic circular run and loop at time zero. [HardComplete.model](../ATL/Complexity/HardComplete.lean) picks an accepting address at the deadline. This is a finite serial Kripke graph satisfying the formula. **Backward.** In any satisfying model, the time bits strictly decrease at every required positive-time edge. Induct on the decoded time of a reachable state. The leaf clause fixes the initial cell, and every witnessed triple consists of three correct earlier values. Therefore each reachable claim is true and the accepting root proves machine acceptance.

With a fixed machine there are constantly many triple alternatives. Explicit carry and borrow tests take $O(d^2)$ syntax occurrences, and initial-row tests take $O((n+1)(d+2))$. Binary atom identifiers and fixed constructor tags cost a further logarithmic factor. A polynomial-time writer can calculate d, loop over bit positions and input indices and emit the clauses without enumerating time rows, tape positions or models. Connect to [SAT-025](reduction-sources.md#one-translation-for-four-signature-conventions) by empty-coalition X and G, preserving support as specified there.

## Binary output length

Let $N$ be the original word length, $d=(N+2)^k+N+2$, and $n,a$ the state and extra symbol counts. Write $c=(3+a)(1+n)$ for the cell count. The translation uses $p=2d+5+c$ atoms. Set $h=n+a+c+c^3+30$, $r=2d+h$ and $b=\mathrm{indexWidth}(p)$.

[HardPayload.bound](../ATL/Complexity/HardPayload.lean) gives at most $220r^2(b+20)$ payload bits. The two polarities of a successor bit duplicate its carry test. An empty fold still writes its terminal Boolean formula. The movement rule repeats exactly three times, so it leaves the quadratic factor unchanged.

[HardWord.exactLength](../ATL/Complexity/HardWord.lean) adds $p+3$ bits for the unary player and atom headers. The payload already includes each one-bit coalition mask. Since $b+20\le r$, the entire word has at most $221r^3$ bits. [HardPolynomial.length](../ATL/Complexity/HardPolynomial.lean) bounds this by

$$221(4+h)^3(N+2)^{3\max(k,1)}.$$

The bound uses a linear majorant for the atom width. The earlier quadratic estimate with a logarithmic factor describes the finer dependence. [HardWriter](../ATL/Complexity/HardWriter.lean) specifies a separate first-halt condition on a deterministic transducer. It can also be met by proving logarithmic work space for a total writer.

## Streaming the reduction

[HardStream.exactStream](../ATL/Complexity/HardStream.lean) equates the emitter with a left fold over the complete canonical word for every bit consumer and starting state. [HardCollect](../ATL/Complexity/HardCollect.lean) instantiates this with a reversed list and a counter. The deadline requires only $d$ positive literals. The machine tables are independent of the input word. The runtime of these Lean functions is outside the tape cost model.

[HardHeaderMachine.prepared](../ATL/Complexity/HardHeaderMachine.lean) starts a deterministic transducer on blank work tape. For $c$ cell symbols the atom count is $2d+5+c$. Finite control prints the one-player header and $5+c$ ones. Four additions first prepare $2d$ in slot three by adding $(N+2)^k$ and $N+2$ twice each. [UnaryOutput](../ATL/Complexity/UnaryOutput.lean) counts down this sum, printing the remaining ones and a terminating zero. Both source registers survive. The head returns to slot four with the input cursor at the left marker.

The resulting prefix is exactly the first $p+3$ bits of the target. For every fixed machine and exponent, [HardHeaderMachine.space and timed](../ATL/Complexity/HardHeaderMachine.lean) prove logarithmic work space and polynomial time for that prefix. The following construction uses [padded binary emission](transducers.md#padded-binary-emission).

## Atom and guard transducer

For clock width $d$ and $p$ atoms, the register width $W$ satisfies $2p<2^W$. [HardAtomSpace](../ATL/Complexity/HardAtomSpace.lean) proves that the marked identifier fits. The zero-based blocks are as follows.

| Field | Identifier |
|---|---|
| Clock bit $j$ | $j$ |
| Position bit $j$ | $d+j$ |
| Branch number $b$ | $2d+2+b$ |
| Cell number $x$ | $2d+5+x$ |

[HardLiveAtom](../ATL/Complexity/HardLiveAtom.lean) reads the loop index from slot four. [HardRange](../ATL/Complexity/HardRange.lean) traverses the indices below $d+z$ in increasing order and clears the counter at the excluded endpoint. The input cursor is unchanged. The deadline and zero guard use $z=0$. Address fields can use $z=2$.

[HardGuardMachine](../ATL/Complexity/HardGuardMachine.lean) starts on blank work tape and emits both headers, the deadline, acceptance, the universal always operator, the one-hot condition and the guard preceding the initial row. It returns with the input head at the left marker and the work head at marker five. The proof covers logarithmic work space and polynomial time for that prefix. [HardGuard.split](../ATL/Complexity/HardGuard.lean) gives the exact remaining suffix. The [local table](../ATL/Complexity/HardStaticRule.lean) is verified as a separate routine.

## Complete supplied SAT reduction

[SuppliedComplete.complete](../ATL/Complexity/SuppliedComplete.lean) proves membership and hardness of the same language, [SATInput.language](../ATL/Complexity/SATInput.lean). A word is accepted exactly when it encodes a supplied signature and a formula satisfiable in a finite CGS. The positivity convention rules out zero players. [SuppliedComplete.executable](../ATL/Complexity/SuppliedComplete.lean) identifies the classification with the Boolean decision on arbitrary binary words.

**Upper bound.** [SATFullDecision.exponential](../ATL/Complexity/SATFullDecision.lean) supplies a deterministic first halt by $2^{364(B+2)^2}$ for $B$ input bits, including malformed inputs.

**Reduction.** Fix any language in [InEXPTIME](../ATL/Complexity/Decision.lean). Its decider and exponent determine a single writer independent of the source word. For every input, the semantic equivalence above gives the finite serial CTL claim. [SerialHardness](../ATL/Complexity/SerialHardness.lean) restricts the source language to the AX/AG fragment in the shared one-player encoding. Its canonical-word theorem checks both directions using unique parsing. [HardWord.correct](../ATL/Complexity/HardWord.lean) transfers satisfiability to the one-player CGS encoding.

**Initial row.** [HardRowLoop](../ATL/Complexity/HardRowLoop.lean) visits the input positions and one final blank. [HardAddressLoop](../ATL/Complexity/HardAddressLoop.lean) reads a copy of the input index by repeated right shifts. It emits exactly $d+2$ address literals and clears the counter. [HardSeedPrint](../ATL/Complexity/HardSeedPrint.lean) emits the head annotation at zero, even on empty input, and includes the default blank clause.

**Temporal clauses.** [HardNested](../ATL/Complexity/HardNested.lean) tests the limit on entry, so the carry test for the lowest bit has no lower literals. [HardTemporal](../ATL/Complexity/HardTemporal.lean) emits both polarities of each update and attaches the fixed transition table. [HardFullWriter.complete](../ATL/Complexity/HardFullWriter.lean) proves exact output at the first halt from blank work tape. If the machine-specific allocation multiplier is $c$, the visited work cells are bounded by

$$ (4+8(3c+2))\lfloor\log_2(N+2)\rfloor. $$

[Configuration counting](../ATL/Complexity/ConfigurationBound.lean) turns total logarithmic-space computation into a polynomial first-halt bound. [SuppliedComplete.pipeline](../ATL/Complexity/SuppliedComplete.lean) connects this writer to the decision machine on its output. The upper bound on the decision stage uses the length of the produced word.

**Scope.** [MMTV08, Theorem 3.2(iii)](../BIBLIOGRAPHY.md#mmtv08) uses a stronger reduction convention. Here the claim is hardness under polynomial-time many-one reductions, with a logarithmic-space witness. [WLWW06, §3(i)](../BIBLIOGRAPHY.md#wlww06) states the supplied problem for ATSs. This library proves the finite CGS formulation directly. An explicit correspondence between the two representations is a separate comparison. The reduction also gives hardness for the fixed one-player language. Each other signature convention needs its own word-level argument.

## Fixed player satisfiability

For each $r>0$, [FixedComplete.complete](../ATL/Complexity/FixedComplete.lean) classifies exactly the words on which `fixedSAT r` returns true. The number of atoms travels in the input. The formula may mention fewer than $r$ distinct players. [WLWW06, Theorem 1.1](../BIBLIOGRAPHY.md#wlww06) states the fixed-set result for ATSs. Here the model class consists of finite CGSs, and the proof uses the supplied-signature decider. The automata construction of [GvD06, §5](../BIBLIOGRAPHY.md#gvd06) and the representation comparison have separate catalogue entries.

**Decision.** [The guard](../ATL/Complexity/FixedReject.lean) checks exactly $r$ ones followed by zero. A match returns the head to the first cell. A mismatched or truncated header stops early. A matching header still requires complete parsing and satisfaction. On $B$ input bits, [the decision theorem](../ATL/Complexity/FixedDecision.lean) charges at most $2r+1+2^{364(B+2)^2}$ steps. Its exponential majorant is $2^{(2r+366)(B+2)^2}$. The membership theorem also holds at zero, where no positive-player input can be accepted.

**Why more players work.** [The fragment proof](../ATL/Complexity/HardFragment.lean) restricts expanded formulas to Boolean operations, AX and AG. Both modal constructors use the empty coalition. [FixedMask.transfer](../ATL/Complexity/FixedMask.lean) applies the strict-extension theorem to this empty support. There is an outsider on either carrier, even with a single player. This argument would fail for unrestricted path quantifiers under the same mask replacement.

**Writing the instance.** For two players, the header starts with `110` and an AX node starts with `01100`. The two trailing zeros encode the empty coalition. Merely changing the player header would shift the parse at the first modal node. [FixedWire.plain](../ATL/Complexity/FixedWire.lean) permits reuse of every Boolean subtree. [FixedBlock.split](../ATL/Complexity/FixedBlock.lean) locates the AG mask and [FixedTemporal](../ATL/Complexity/FixedTemporal.lean) covers the AX fields in the update and transition rules. Each mask is a fixed output routine for the chosen $r$.

[FixedWriter.complete](../ATL/Complexity/FixedWriter.lean) proves first halt with the exact canonical output and an eight-slot work bound. Configuration counting yields polynomial time. [FixedComplete.pipeline](../ATL/Complexity/FixedComplete.lean) connects the writer to the decision machine for the same $r$. Its decision bound uses the output length. The reduction can leave all players unnamed, which explains why tight satisfiability needs a separate argument.

## Finite validity

[ValidComplete.complete](../ATL/Complexity/ValidComplete.lean) classifies exactly the binary words accepted by `fixedValid r` for each fixed $r>0$. The atom alphabet travels with the input. This is the finite CGS validity consequence of the fixed-player satisfiability classification, with the costs of binary input handling included.

**Decision.** The empty word fails both validity and satisfiability. Complementing the entire SAT machine would therefore give a wrong answer. [ValidDecision](../ATL/Complexity/ValidDecision.lean) tests the fixed signature, then [ValidTag](../ATL/Complexity/ValidTag.lean) locates both unary delimiters and inserts `001` before the body. A missing delimiter rejects. Every pass inserts a single bit by carrying displaced bits to the first blank and rewinding. The three passes insert one, zero and zero at the same position, using $6B+15$ steps for an original length $B$.

[ValidSyntax.remove](../ATL/Complexity/ValidSyntax.lean) shows that a canonical transformed word must have come from a canonical word with the same headers. Thus insertion cannot repair a truncated body or hide trailing data. [ValidUnsat](../ATL/Complexity/ValidUnsat.lean) keeps the full parser and flips only the solver after successful validation. The combined clock is

$$
2r+1+6B+15+2^{364(B+5)^2} \le 2^{(2r+3300)(B+2)^2}.
$$

**Hardness.** For any EXPTIME language $L$, take a decider for its complement. The SAT reduction yields a satisfiable formula exactly outside $L$. [ValidWriter](../ATL/Complexity/ValidWriter.lean) emits the negation code immediately after the headers. Its output is always a canonical word of the correct signature, and the added routine preserves the eight work slots. The resulting formula is valid exactly on $L$. [The pipeline](../ATL/Complexity/ValidComplete.lean) gives a logarithmic-space map, a polynomial first-halt bound and a decision clock in the output length.

## Tight and general hardness

The [one-player reduction](../ATL/Complexity/FixedMask.lean) only uses empty masks. For [general satisfiability](../ATL/Complexity/GeneralHard.lean), its one player already lies outside the support. The strict-extension theorem therefore applies directly.

For [tight satisfiability](../ATL/Complexity/TightPad.lean), empty support cannot name a positive carrier. Let $P$ assert that the only player can enforce a chosen atom at the next state. Add $\neg(P\lor\neg P)$ as the left disjunct of the reduction. This disjunct mentions the player and is false at every state. The original formula determines the answer. [TightWriter](../ATL/Complexity/TightWriter.lean) reuses the center tag atom twice, with the correct index width, before resuming the ordinary reduction.

[TightHard.both](../ATL/Complexity/TightHard.lean) gives the two lower bounds under polynomial-time many-one reductions. Both writers use logarithmic space. The general and tight upper bounds follow below. These direct reductions leave the general AX/AG word translation in SAT-025 separate.

## General satisfiability

[GeneralComplete.complete](../ATL/Complexity/GeneralComplete.lean) pairs the [direct reduction](../ATL/Complexity/GeneralHard.lean) with membership for the same binary language, `generalSAT w = true`. The finite CGS formulation permits unnamed players. [WLWW06, Theorem 3.1(ii)](../BIBLIOGRAPHY.md#wlww06) states the related ATS problem. A representation theorem between the two model classes remains a separate comparison.

**Why one extra position suffices.** The [support theorem](player-support.md) equates all strict extensions. Keeping every original position and introducing a fresh player yields such an extension. With two source positions, mask `10` becomes `010`. No original player changes membership. With zero positions, the empty mask becomes `0`, so even this case has a positive target signature.

**How the machine implements it.** [FreshPrepare](../ATL/Complexity/FreshPrepare.lean) inserts one leading bit before checking the two unary headers. The two temporary negative cells supply the auxiliary field needed by the existing atom and mask readers. [FreshToken](../ATL/Complexity/FreshToken.lean) checks the three-bit tag. Atom indices retain their bound. Boolean operators have no following field. A strategic operator first inserts a zero at the cursor and then consumes the enlarged mask. This order lets a single reader handle every original width.

**What happens to malformed words.** Broken headers and unreadable tokens reject immediately. An empty body cannot be a tree. A readable sequence can still have extra roots or missing operands. [FreshCode.reflect](../ATL/Complexity/FreshCode.lean) uses preservation of operator arity to recover a source forest from any target forest. [FreshSyntax.transfer](../ATL/Complexity/FreshSyntax.lean) combines this fact with uniqueness of the instruction stream. If the transformed stream parses as a complete tree, so did the source. Thus the supplied solver can perform the final tree check. The transformation need only preserve the answer on malformed words.

**Cost.** Each successful token consumes at least three source bits and inserts at most one bit. [The loop](../ATL/Complexity/FreshLoop.lean) bounds the current tape length plus the length of the unread suffix by $2B+6$ for an original length $B$. Each token costs at most a cubic polynomial. [The reset](../ATL/Complexity/FreshReset.lean) erases the auxiliary field and restores the head to position zero. The resulting word has length at most $2B+1$. [FreshClock](../ATL/Complexity/FreshClock.lean) proves a conversion bound of $3000(B+2)^4$ and the combined estimate

$$
T_{\mathrm{prepare}}(B)+2^{364(2B+3)^2}\le 2^{1467(B+2)^2}.
$$

[GeneralDecision](../ATL/Complexity/GeneralDecision.lean) links both phases on the same tape. The bound counts transitions up to first halt. It makes no claim about optimal constants or wall-clock execution time.

## Tight satisfiability

[TightComplete.complete](../ATL/Complexity/TightComplete.lean) pairs the [one-player hardness proof](../ATL/Complexity/TightHard.lean) with a deterministic decision machine on the same binary language. The target uses finite CGSs with a positive carrier consisting exactly of the players mentioned in coalition masks. [WLWW06, Theorem 3.1(iii)](../BIBLIOGRAPHY.md#wlww06) states the related ATS problem. The CGS proof gives a direct classification under polynomial-time many-one reductions. The separate ATS comparison remains in the catalogue.

**One list for the whole formula.** Suppose a formula has five player positions. Its left branch uses `01000` and its right branch uses `00010`. The two players occur in different positions. Keeping columns 1 and 3, numbered from zero, gives `10` and `01`. Compacting the two branches independently would give `1` twice, conflating the players. [ExactCode.support](../ATL/Complexity/ExactCode.lean) proves that the disjunction of each column agrees with the typed occurrence test. The projection preserves operator arities, atom indices and the order of the retained names.

**Validate first.** [ExactPrepare.run](../ATL/Complexity/ExactPrepare.lean) checks both headers and the entire original tree before deleting any bits. The indexer marks the first bit of each constructor. [ExactInput](../ATL/Complexity/ExactInput.lean) recovers the marked list from the physical tape. A zero-width source has empty support and rejects immediately. A positive width with all masks empty compacts to a zero-width target, which the supplied decider rejects. This distinction matters because the general convention permits an outsider.

**Column passes.** [ExactControl](../ATL/Complexity/ExactControl.lean) uses finite control and the indexed alphabet. In each pass the header identifies the next unprocessed player. The rightward scan marks the corresponding bit in every strategic field and remembers whether any was set. The leftward scan applies the same keep or delete decision to the header position and all marked bits. [ExactPasses.loop](../ATL/Complexity/ExactPasses.lean) proves that the list of processed positions grows in the original order and that tape length stays constant through these passes.

**Packing.** After all decisions, the machine moves from right to left. At a deleted position the suffix is already binary. [ExactDelete](../ATL/Complexity/ExactDelete.lean) pulls this suffix one cell left and restores the blank at the end. [ExactOutput.output](../ATL/Complexity/ExactOutput.lean) identifies the resulting bits with the canonical encoding of the typed compact tree. [ExactTape.call](../ATL/Complexity/ExactTape.lean) includes erasure of the auxiliary header and restoration of the input head to zero.

**First halt.** On $B$ input bits, [ExactClock](../ATL/Complexity/ExactClock.lean) bounds compression after indexing by $4(B+2)^2$. Including validation and indexing gives at most $93(B+5)^5$ preparation ticks. The output has at most $B$ bits, so the complete machine satisfies

$$
T_{\mathrm{prepare}}(B)+2^{364(B+2)^2}\le 2^{365(B+2)^2}.
$$

[TightComplete.pipeline](../ATL/Complexity/TightComplete.lean) supplies a logarithmic-space reduction with a polynomial first-halt bound and a decision clock in the output length. The concrete constants are upper bounds for the chosen machine.

## Proof boundary

The [finite checks](synthesis-checks.md#local-computation) cover the recurrence and bit tests on small alphabets. Lean verifies both tape simulations, the backward recurrence and the clock inequalities. The game semantics, numbering and binary map for MC-007 are verified. The MC-007 writer bound is proved. [HardReduction.semantic](../ATL/Complexity/HardReduction.lean) proves the SAT-011 semantic equivalence with exponent $(n+2)^k$. [HardFragment](../ATL/Complexity/HardFragment.lean) checks the syntax after expansion. This matches the model and operator conventions of [MMTV08 §2 and Theorem 3.2](../BIBLIOGRAPHY.md#mmtv08). The construction here uses deterministic cell claims. The word bound, stream identity and complete transducer are verified. The general machine uses one extra player. The tight machine retains precisely the globally mentioned players. The source-specific circuit theorems MC-013 and SAT-031 retain their own open status. No assertion of novelty is made.
