# Reverse execution on the indexed tape

[Validation and marking](validation-machine.md) · [Stack specification](word-evaluation.md) · [Verification](../PROGRESS.md#reverse-execution-checkpoint)

## What is unconditional?

Given any input word, [IndexedCall.complete](../ATL/Complexity/IndexedCall.lean) proves first halt with the same answer as the syntax validator. A valid input finishes at cell −3, with the entire indexed tape preserved. The control checks the encoding and traverses the program. It does not answer the semantic query.

Given a valid indexed tape and the appropriate stack, [MarkedNeg.handles](../ATL/Complexity/MarkedNeg.lean) and [StackDisj.handles](../ATL/Complexity/StackDisj.lean) implement the negation and disjunction steps. They start and end on the same instruction. Each produces exactly the tape specified by the corresponding successful step of [RegionStack](../ATL/Encoding/RegionStack.lean).

[BooleanCore.sufficient](../ATL/Complexity/BooleanCore.lean) is conditional. The [readout proof](atom-selection.md) supplies its last premise. The [extended alphabet](row-index.md) supplies an atom handler. The [region driver](region-decision.md) implements X on a larger alphabet. [FullDriver](explicit-completeness.md) integrates both temporal operations on the final alphabet. The machines and polynomial must work across all canonical inputs. The theorem does not establish MC-006 by itself.

## Why the walk is linear

Write $N$ for input length, $L$ for syntax nodes, $q$ for states and $j$ for a zero-based instruction address. The right blank is at $N$. The auxiliary bits occupy −2 and −1. Cell −3 separates the stack from the auxiliary header.

[PreviousMark.seek](../ATL/Complexity/PreviousMark.lean) first steps left, even if the current cell is marked. It then crosses unmarked data, stopping on a marked cell or on the blank delimiter. A zero data bit is occupied. From $i$ to $j$ this takes $i-j+1$ ticks without writes to the logical contents. [RemainingMarks](../ATL/Complexity/RemainingMarks.lean) identifies the next mark and proves the invariant for all remaining addresses. Cells below −3 may change freely.

[LocatedOps.program](../ATL/Complexity/LocatedOps.lean) pairs those addresses with actual instruction prefixes including their variable-length fields. Reversing prefix code processes the right child first. In particular the left argument of U is on top when its instruction runs.

| Operation | Exact ticks or upper bound |
|---|---:|
| All predecessor calls, including the last miss | $N+4+L$ |
| [Read-only loop](../ATL/Complexity/ReverseRoute.lean) including transfers | $N+5+3L$ |
| Validation, indexing and read-only loop | at most $223(N+5)^6+2N+5$ |
| [Execution driver](../ATL/Complexity/MarkedLoop.lean) with nonempty schedule, excluding body ticks | $N+3+3L$ |
| [Operator switch](../ATL/Complexity/OperatorSwitch.lean) per valid instruction | $6$ additional ticks |

The distances sum to $N+3$. There are $L+1$ searches. The read-only loop pays one transition before each search and one after each hit. The execution driver calls its first search directly and enters its first body through a link without an extra transition. Hence the two-tick difference. Each valid tag is read in three ticks and rewound in three. The two unused tags cannot occur under the input promise.

## A physical stack

[RegionTape](../ATL/Complexity/RegionTape.lean) stores each report as $q$ bits in state order followed by one separator. Probe and sweep counts are mathematical accounting data. They are never needed by the truth-bit operations. For $h$ entries, $S=h(q+1)$ cells are occupied from $-3-S$ to $-4$, with the top furthest left. At instruction boundaries $h≤L$, hence $S≤N(N+1)$. This bound concerns the representation at boundaries. Future handlers must account for temporary storage separately.

[StackTrip](../ATL/Complexity/StackTrip.lean) replaces a marked bit by a distinct return symbol, moves to −3 and restores the original bit after the stack routine. No other instruction mark can be mistaken for this symbol. The two trips together take $2j+8$ ticks, including both endpoint operations. The stack may change height.

* **Negation.** Scan to the far end, reverse direction, complement exactly the first vector and cross the remaining stack unchanged. The delimiter routine costs $2S+3$ ticks. The full handler before tag selection costs $2S+2j+11$.
* **Disjunction.** Each [pair round](../ATL/Complexity/PairRound.lean) erases one upper bit, carries it past the upper suffix and the separator, skips the tagged lower prefix and writes a tagged OR result. Returning to the first blank locates the next upper bit. Across the two vectors there are always $q-1$ bits to skip in the outward direction. A round takes $2q+3$ ticks. [Cleanup](../ATL/Complexity/PairFinish.lean) erases the old upper separator and unpacks the result. If $T$ cells lie below the two operands, the delimiter routine costs $S+q(2q+3)+q+T+5$ ticks. Add $2j+8$ for the round trip. The same pairing lemma works for an arbitrary Boolean function.

## Atom copies and the missing navigation

[LabelAddress](../ATL/Complexity/LabelAddress.lean) locates the bit at the length of the headers and initial index, plus the total length of preceding rows, plus the atom number. The proof uses the actual variable-length rows. All those positions are unmarked. [CopyLabel](../ATL/Complexity/CopyLabel.lean) reads the bit at a supplied address $j$, pushes it and returns to $j$ in $2S+2j+13$ ticks for a current strip of length $S$.

[AtomCopies.assemble](../ATL/Complexity/AtomCopies.lean) first pushes a separator. Copying in descending state order then places state zero at the leftmost end. Its inductive schedule links output tapes to input tapes. It does **not** link successive head positions. Computing the address in a proof is insufficient to move the machine there. The [within-row control](atom-selection.md) now locates the selected label. The first state is accessible from the operator cursor. The [row bit](row-index.md) supports traversal across variable-length rows.

## Composition with validation

[StackDriver.simulate](../ATL/Complexity/StackDriver.lean) uses the bound on stack growth and the correctness of reversed code. It requires a successful handler only on a matching marked instruction, an input stack of height below $L$ and a defined semantic step. Under these premises [StackCriterion](../ATL/Complexity/StackCriterion.lean) composes indexing, execution and readout on the canonical image. [RegionAnswer.readout](../ATL/Complexity/RegionAnswer.lean) works on every singleton report at −3. The previously proved validation equivalence then pays for rejection of malformed inputs.

These are implementation lemmas for the binary language. They do not address the separate [indexed worklist bound](model-checking-plan.md) in terms of transition entries and formula length.
