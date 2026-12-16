# A shared selector for labels and final truth

[Reverse execution](reverse-execution.md) · [Verification record](../PROGRESS.md#selection-checkpoint) · [Remaining work](../ESTADO.md#next-block)

Two operations have the same shape. A binary atom number selects a bit of the current row. A binary state number selects a bit of the last truth region. Both bit vectors are in increasing index order. Their selected fields lie to the right of the vectors on the integer tape.

## Contracts and boundaries

| Theorem | Initial configuration | Proved effect |
|---|---|---|
| [RowLookup.seek](../ATL/Complexity/RowLookup.lean) | First label of any actual row, indexed input, temporary atom fence | Reach the selected label and restore the whole tape |
| [RowSample.call](../ATL/Complexity/RowSample.lean) | Same cursor and a dense stack, possibly partial | Push the selected bit and return to that label |
| [FirstAtom.sample](../ATL/Complexity/FirstAtom.lean) | Marked atom and a stack of reports | Push a separator and the first state's bit, return to the tag with the input intact |
| [FirstAtom.singleton](../ATL/Complexity/FirstAtom.lean) | Same, with exactly one state | Implement the entire semantic atom step |
| [RegionAnswer.readout](../ATL/Complexity/RegionAnswer.lean) | Cell −3 on an indexed game with any singleton report | Halt with the report's truth at the given start state, within $20(N+2)^2$ ticks |

Here $N$ is the original word length. These are uniform finite controls under the indicated configuration hypotheses. In particular a multi-state game requires more than the first bit. The selector can start at **any** row, but reaching the next required row is still an explicit premise.

## How a binary index moves the head

Let $i$ be the first candidate bit, $k$ the position just before the index, $d=k-i$, $w$ the index width and $a$ its unsigned value. The candidate bits through $i+a$ must be ordinary binary symbols and $i+a<k$. The gap must exclude the three temporary symbols for the fence and the two pin values. It may contain blanks and instruction marks. The symbol following the field must stop the digit scanner.

[TagSpan](../ATL/Complexity/TagSpan.lean) excludes a premature instruction mark inside the field. For an atom starting at $j$, the last zero of tag 000 is at $k=j+2$. [AtomSite](../ATL/Complexity/AtomSite.lean) identifies the original bits in most-significant-first order and proves that a following instruction or the right blank ends the scan.

1. Pin the current candidate, retaining its value. Cross to the fence and then to the low bit.
2. Subtract one toward the high end. The [register](../ATL/Complexity/AtomRegister.lean) uses ordinary symbols for unchanged digits and two spare symbols for changed digits. Either version determines both the original and the current value. The list used for the arithmetic proof is reversed. The machine never reverses the input.
3. On success, return to the pin, restore its bit and advance one cell. On underflow, restore the original index, return to the pin and halt there without advancing.

For example, index 4 in a three-bit field starts as 100. The first debit produces 011. After four successful debits the pin is at offset four. The next debit underflows and restores 100. A zero index takes just the terminal round.

[LabelLookup.exactCost](../ATL/Complexity/LabelLookup.lean) gives an equality for the total selection time $T$.

$$
T+a(a+1)=(a+1)(2d+2w+3)+2w+2.
$$

The first round costs $2d+2w+3$ before cleanup. Each successful advance reduces the next round by two ticks. The last round adds $2w+2$ for restoration. For an actual row, [RowLookup.bound](../ATL/Complexity/RowLookup.lean) gives $T≤(N+1)(4N+7)+2N+2$. Copying from address $i+a$ adds $2S+2(i+a)+13$ ticks when the current strip has $S$ cells. [CopyLabel.framed](../ATL/Complexity/CopyLabel.lean) permits a fence beyond that address because only the prefix on the return route must be free of the copy marker.

## Starting with a live stack

[PrefixTrack](../ATL/Complexity/PrefixTrack.lean) uses the existing 24-symbol tape to simulate a six-symbol reader with a passive three-valued track. It distinguishes ordinary data, instruction marks and the temporary fence. On the nonnegative cells its projection is exactly the original word. [StoredWidth](../ATL/Complexity/StoredWidth.lean) generalizes the width proof to arbitrary finite left storage. Thus the original header and width checks can run while the truth stack remains in place. The auxiliary header at −2 and −1 is outside the projected input.

[TagEntry](../ATL/Complexity/TagEntry.lean) installs the fence, rewinds and stops at −3. A separator push and three right moves allow the projected reader to start at zero. After the first sample [TagExit](../ATL/Complexity/TagExit.lean) finds the fence and restores the original tag. The upper bound from tag to tag is $8(N+2)^2+(N+1)(4N+7)+6N+4S+35$ for an initial stack occupying $S$ cells.

## Why readout can be destructive

The final report occupies $q+1$ cells for $q$ states. Its first bit is at $-4-q$. [ReadoutPrefix](../ATL/Complexity/ReadoutPrefix.lean) locates the end of the start index. [ReadoutCut](../ATL/Complexity/ReadoutCut.lean) replaces the first label with a blank and rereads the three headers. [StartRegister](../ATL/Complexity/StartRegister.lean) fences the final header zero. From the first report bit the same selector now traverses the separator, the blank at −3, the auxiliary bits and the size headers. The final control reads the selected truth bit. A false bit is a valid negative decision.

The answer is terminal, so no later body depends on the overwritten data. The [readout contract](../ATL/Complexity/StackCriterion.lean) requires only the first answer and its budget. The body contract for an atom instead requires an exact reusable tape.

## Remaining obligations

[ExecutionCriterion.sufficient](../ATL/Complexity/ExecutionCriterion.lean) supplies the readout in the earlier criterion. [NavigationCriterion.sufficient](../ATL/Complexity/NavigationCriterion.lean) further reduces the atom premise to [two uniform controls](../ATL/Complexity/RowNavigation.lean). One must move from the first row to the last. The other starts at the selected label after a copy. It must reach the start of the preceding row or signal exhaustion at row zero. Both must preserve the indexed tape, fence and partial stack.

[SampleLoop.allRows](../ATL/Complexity/SampleLoop.lean) accounts for every intervening cursor transfer under those hypotheses. Descending order puts state zero at the left edge of the finished vector. If the two navigation calls each cost at most $c(N+2)^d$, the [conditional atom handler](../ATL/Complexity/AtomCriterion.lean) costs at most $(c+32)(N+2)^{d+3}$. The [row index](row-index.md) realizes the same navigation obligations on an enlarged alphabet and gives a cubic atom handler. The original 21-work-symbol interface remains an alternative. The [region decision](region-decision.md) includes X. [FullDecision](explicit-completeness.md) adds strong U preparation and full temporal dispatch. None of these one-tape estimates concerns the separate indexed complexity target.
