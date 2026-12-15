# The first row on a decision tape

[Motivation](research-decisions.md#why-build-an-actual-decision-tape-prefix) · [Binary format](binary-games.md) · [Machine conventions](machine-choice.md#common-machine-interface) · [Proof status](../PROGRESS.md#decision-prefix-checkpoint)

## The contract

[GamePrefix.machine](../ATL/Complexity/GamePrefix.lean) starts on cell zero of the original two-way decision tape. The finite control is independent of the word. [RowHandoff.complete](../ATL/Complexity/RowHandoff.lean) proves that, on every word of length $N$, the first halt occurs within $16(N+2)^2$ ticks. The answer is true exactly when the word has the following prefix.

| Field | Encoding | Check |
|---|---|---|
| Players, atoms, states | Unary $k,p,q$, each terminated by zero | All three values are positive |
| Start state | $d=⌊\log_2(q-1)⌋+1$ bits, with $d=1$ for $q=1$ | All bits are present and the unsigned value is below $q$ |

On success the entire tape is unchanged and the head is at offset $k+p+q+3+d$. This is the first bit after the prefix. For a valid instance it is the first label of state zero, regardless of the designated start state. A suffix of length zero is legal for the **prefix** language and illegal for a complete instance. On failure [RowHandoff.reject](../ATL/Complexity/RowHandoff.lean) proves that the original model checker also rejects. Failure on a truncated binary field can leave work marks behind. No continuation runs on that branch.

For example, the word `10 10 10 0` has positive sizes and the sole legal start state. The prefix machine accepts it. The game decoder rejects it because no rows or formula follow. For `10 10 1110 11`, the length test succeeds but the code represents 3 in a game with states 0, 1 and 2. The comparison rejects. Spaces are shown only for readability.

### Example runs

These are measured first halts from the Lean tick function. Offsets are zero-based. The final column is the separate reference decision on the whole word.

| Word | Ticks | Prefix accepted | Head | Model check |
|---|---:|---|---:|---|
| `10 10 10 0` | 46 | Yes | 7 | False |
| `10 10 1110 1` | 30 | No | 9 | False |
| `10 10 1110 11` | 76 | No | 8 | False |
| `10 10 1110 10` | 111 | Yes | 10 | False |
| [38-bit forcing example](binary-games.md#a-38-bit-example) | 60 | Yes | 9 | True |

The second row reaches a blank while looking for the missing bit. The third compares a full field and returns to its first bit before rejecting. The fourth succeeds, so it pays for advancing across the restored field. These traces illustrate the control flow. They do not enter the proof of the time bound.

## From local paths to first halt

[TickPath.Path](../ATL/Complexity/TickPath.lean) relates arbitrary configurations by an exact number of ticks. Every source of a step must be live. This excludes the frozen steps of a halted configuration. Paths compose by addition and [first_iff](../ATL/Complexity/TickPath.lean) connects a segment from the initial configuration to the first halt.

[DecisionLink](../ATL/Complexity/DecisionLink.lean) redirects both local answers to selected controls of another machine. It relabels the targets of existing transitions, so no extra tick is needed for a handoff. [DecisionSeq.follow](../ATL/Complexity/DecisionSeq.lean) uses rejection as a final answer and success as the entrance to the continuation. A component that would answer immediately is covered as well.

[InputCursor](../ATL/Complexity/InputCursor.lean) prescribes a suffix and its first following blank. [UnaryHeader](../ATL/Complexity/UnaryHeader.lean) requires one or more ones and then a zero. It takes precisely $v+1$ ticks to consume a successful field of value $v$. An initial zero or a missing terminator fails at the offending cell. [HeaderSequence](../ATL/Complexity/HeaderSequence.lean) proves the $N+1$ bound on all words for any fixed number of headers, including zero. [GameHeaders](../ATL/Complexity/GameHeaders.lean) specializes to three and passes the unmodified counts to the next control.

## Computing the index width in place

[TapeView](../ATL/Complexity/TapeView.lean) describes the tape by two finite lists around the head. [TapeSweep](../ATL/Complexity/TapeSweep.lean) proves one tick per traversed cell. List reversal here describes the proof representation. The machine itself reads and writes only the scanned symbol.

1. Rewind from the prospective start field to the state header, using the preceding atom delimiter as the left guard. Reserve one of the $q$ unary digits. There are now $q-1$ active digits.
2. On each pass, mark every other active digit as inactive. [WidthControl.quotient](../ATL/Complexity/WidthControl.lean) proves that an active count $m$ becomes $⌊m/2⌋$ without changing the physical field length. Two flags track parity and whether a pair has occurred.
3. Mark the next input bit using a work symbol that records its original value. A blank signals truncation. Repeat precisely when the old count was at least two. The initial pass is mandatory even when the count is zero.
4. Restore the unary header and return to the leftmost marked input bit. [WidthLoop](../ATL/Complexity/WidthLoop.lean) proves the number of passes. [WidthEntry](../ATL/Complexity/WidthEntry.lean) identifies the absolute head and tape. [WidthCheck.prepare](../ATL/Complexity/WidthCheck.lean) exposes the marked field for the next control.

## Comparing the value

The binary field is stored most significant bit first. Repeated halving of $q-1$ exposes the low bits first. [ComparePass](../ATL/Complexity/ComparePass.lean) therefore locates the **rightmost** remaining mark, reads its bit and restores that cell. On equal digits the comparison flag is unchanged. At an unequal pair the more significant digit decides. The flag starts true so equality is allowed.

[IndexOrder.smaller](../ATL/Complexity/IndexOrder.lean) proves the invariant. For the unprocessed prefix $u$, bound $m$ and flag $b$, the required condition is

$$
\operatorname{value}(u)+[\neg b] ≤ m.
$$

Removing the last digit, updating the flag and dividing the bound by two preserves this condition. The unprocessed word is eventually empty and the bound zero. [IndexOrder.valid](../ATL/Complexity/IndexOrder.lean) links the numeric comparison to the existing decoder at the prescribed width. [CompareLoop](../ATL/Complexity/CompareLoop.lean) restores the original tape on either comparison outcome and returns to the first index bit. On acceptance [StartIndex](../ATL/Complexity/StartIndex.lean) runs the width scanner once more with cleanup to position the head after the field.

## Tick accounting and remaining work

The proof uses conservative bounds to cover all prefix lengths, including the empty word. Put $B=N+4+(N+1)(4N+12)$. The header sequence costs at most $N+1$. The marking pass is bounded by $B$. Entering and running the comparison costs at most $2+N(6N+14)$. The final advance is bounded by $B$. [RowHandoff.quadratic](../ATL/Complexity/RowHandoff.lean) bounds the sum by $16(N+2)^2$. Rejection may stop after only part of this schedule.

[RowHandoff.prefix_inP](../ATL/Complexity/RowHandoff.lean) concerns only the prefix language. To obtain MC-006, supply one continuation satisfying `RowHandoff.Solves` for every signature, start state and remaining word. It has access to the original validated prefix on the tape. It must handle invalid suffixes as well as valid games. [RowHandoff.composed](../ATL/Complexity/RowHandoff.lean) adds the two time budgets and `polynomial` proves that a polynomial continuation would suffice.

The [row-cursor diagnostic](../checks/RowCursor.lean) links a concrete one-tick continuation. Its correctness theorem assumes an encoded game with start state zero and the formula consisting of atom zero. It checks the handoff against the original semantics under that promise. It cannot replace validation of a general game.
