# Generating a row of successor truth bits

[Checkpoint](../PROGRESS.md#successor-stream-checkpoint) · [Earlier local query](predecessor-machine.md) · [Research decisions](research-decisions.md#why-keep-the-successor-stream-contiguous)

## The proved interface

Fix a canonical pointed game word of N bits, a state s and a report r with one truth bit per state. Let A be the first successor address in the selected row, D the encoded index width and E the number of full action profiles there. The table occupies the half-open interval [A,B) with B = A + ED. For each ordinal n below E, the output at A+n must be the bit of r at the destination encoded at A+nD.

[SuccessorStream.call](../ATL/Complexity/SuccessorStream.lean) provides a fixed one-tape machine with a bound of 21(N+2)³ live ticks. Its successful answer signals that the stream is ready. The individual truth values are on the tape. A row of entirely false hits is a successful computation.

The starting tape is [DistanceStream.input](../ATL/Complexity/DistanceStream.lean). The requirements are explicit.

- The data track contains r in state order immediately to the left of cell zero, then the original word. Outside those blocks it is blank.
- The auxiliary track has a false pin at the first bit of the initial-state index and a true pin one cell past that index. The head begins at the latter position.
- A and B have the first and last tags. At B the output component also contains a true marker. There are no interior tags or precomputed hit bits.

At completion the head is at A. The original word and vector are preserved at every integer position. The two table tags remain. The header pins and temporary width marker are consumed. Exactly E output cells beginning at A contain a value. [StreamTransfer.exactBits](../ATL/Complexity/StreamTransfer.lean) proves option-valued equality with the required hit sequence before any filtering. Repeated destinations occupy distinct cells.

## Why this computes the required sequence

The explicit encoding enumerates joint profiles with the last player varying fastest. [GameQuery.stream](../ATL/Complexity/GameQuery.lean) identifies their truth values with the indexed reads. [HitSchedule](../ATL/Complexity/HitSchedule.lean) locates every such field. The new control realizes a sequence of the physical reads on a common tape.

1. **Derive the width.** The initial-state index and every successor index range over the same states. [DistanceLoop](../ATL/Complexity/DistanceLoop.lean) moves the right header pin left one step per round, moving the marker at B right by one. The final marker is at B+D, potentially outside the word. The tape model permits this, and cleanup visits that cell.
2. **Make the cuts.** [StrideLoop](../ATL/Complexity/StrideLoop.lean) scans the table. Each table cell advances a unary counter beyond B. Encountering the distance marker resets the counter and labels the next field, with priority for the terminal tag. The proof uses a field ordinal and offset. The machine uses neither a supplied list of positions nor a numeric loop bound.
3. **Isolate a field.** Starting at j, [FenceEntry](../ATL/Complexity/FenceEntry.lean) skips its own tag before looking for j+D. It saves the symbol there and temporarily exposes a blank. Returning to j−1 it saves the preceding symbol and installs a fence. The first blank to the left of the adjacent vector determines where lookup begins. [FenceExit](../ATL/Complexity/FenceExit.lean) preserves the Boolean answer while restoring both neighbours. The step ends at j+D. For D = 1, the preceding position may itself carry a field tag.
4. **Append compactly.** [AppendHit](../ATL/Complexity/AppendHit.lean) pins j+D, finds the table start and seeks the first unused result slot. The inequality A+n < A+(n+1)D ensures that writing a result never overwrites the return pin. The tag at the restored pin determines whether another field remains. Neither a false result nor a repeated destination shortens the traversal.
5. **Restore the boundaries.** [StrideCleanup](../ATL/Complexity/StrideCleanup.lean) removes the internal tags. [DistanceErase](../ATL/Complexity/DistanceErase.lean) passes the exclusive table end before looking for the external marker, so a true hit inside the table cannot trigger erasure. It returns to A.

## Accounting and limitations

| Component | Tick bound |
|---|---:|
| One autonomous read with cuts marked | 10(N+2)² |
| Append from return position p | Exactly 2(p−A)+2 |
| Entire stream with an initial directory | 14(N+2)³ |
| Directory construction, stream and removal with distance marker | 17(N+2)³ |
| Including width transfer from the header | 20(N+2)³ |
| Including final marker removal | 21(N+2)³ |

The last four bounds are cumulative. The [auxiliary representation](../ATL/Complexity/FieldCell.lean) uses 864 work symbols to retain the active lookup symbol, the tag, an optional saved neighbour and an optional output. The three values of an optional bit distinguish absence from both Boolean values.

[StreamTransfer.frame](../ATL/Complexity/StreamTransfer.lean) gives exactly the input expected by the previous 72-work-symbol row query when a specification extracts the generated stream and arranges the frame. The extraction and layout operations still need a physical implementation. In particular that frame starts its reply bits after a stop cell, while the stream begins at the first table entry. The current proof also assumes row endpoints, two header pins and the adjacent vector. A full strategic instruction must prepare them from the indexed stack, preserve the surrounding data, write the region and charge all iterations.

These are local implementation bounds toward MC-006. The explicit-game classification in [LMO08, §3.1](../BIBLIOGRAPHY.md#lmo08) and the indexed time target in [AHK02, Theorem 5.2](../BIBLIOGRAPHY.md#ahk02) remain distinct from these bounds.

The number of control states is fixed before the input is chosen. These sizes describe this construction without an optimality claim.

```lean
import ATL
open ATL.Complexity
example : Machine 28 864 := SuccessorStep.machine
example : Machine 81 864 := SuccessorStream.machine
```
