# A physical predecessor query on one row

[Verification](../PROGRESS.md#predecessor-checkpoint) · [Earlier search algorithm](row-index.md#two-counters-for-a-predecessor) · [Design decisions](research-decisions.md#why-compare-aligned-menus) · [Next step](../ESTADO.md#next-block)

## What is proved

[GameQuery.semantic](../ATL/Complexity/GameQuery.lean) fixes a single finite machine before choosing the game. Given a state s, coalition mask c and a report representing P, its answer on the local frame is true exactly when the coalition can force the next state into P. The report can contain any truth vector. [GameQuery.call](../ATL/Complexity/GameQuery.lean) equates the answer to the corresponding bit of RegionPass.next without a semantic assumption.

If N is the bit length of the canonical game word, the call takes at most 21(N+2)³ ticks. Its final tape and head are exactly its initial tape and head on either answer. This is a local call with a prepared input. The complete ATL word problem remains open in MC-006. [AHK02, Theorem 5.2](../BIBLIOGRAPHY.md#ahk02) gives the classification and indexed bound. [LMO08, §3.1](../BIBLIOGRAPHY.md#lmo08) discusses the role of the controllable predecessor for explicit structures. The following machine, alphabet and constants are implementation choices.

## The input boundary

[FrameLayout.input](../ATL/Complexity/FrameLayout.lean) pairs two symbol tracks and a bit in each cell of a single integer tape. The physical machine has 344 control states, 72 work symbols, two binary input symbols and blank. These are construction sizes with no claim of minimality. The extra bit starts clear. Both tracks have a left guard, a window of width D and a stop on the right. The head starts on the last cell of the window. D counts the actual unary menu bits, including the zero following each player's units.

| Track | Window | Immediately after the stop |
|---|---|---|
| Candidate | Original unary menu in player order | Reversed coalition mask, then blank |
| Reply | D blanks | One truth bit per successor field, then blank |

The two tracks share an arbitrary finite left context. Each has its own arbitrary right context after the blank. The supplied hit sequence is indexed by full profiles in the order of the encoded table, including repeated destinations. The mask and hit sequences can have different lengths. No delimiter flags, precomputed winning move or second menu copy are supplied.

For a concrete example let two players have two actions each and let the successor truth sequence be 1, 1, 0, 0. Selecting the first player's first action forces truth. Selecting only the second player cannot avoid the second row of this two-by-two table. In particular swapping the two mask positions would change the answer.

## Execution

1. [MenuClone](../ATL/Complexity/MenuClone.lean) copies the menu to the empty reply window. Both copies are aligned throughout the search.
2. [MaskPass](../ATL/Complexity/MaskPass.lean) distributes the contiguous mask to menu delimiters. It reads the last player first. One pass inks visited delimiters and the next removes ink. The stored mask stream resets after its last read. Positivity of the player count is used here.
3. [MaskRound](../ATL/Complexity/MaskRound.lean) tests equality of the two spent suffixes at each selected digit. Equal widths follow from the common menu shape. Empty coalitions ignore every digit. Full coalitions require equality on every digit. A mismatch persists through the return path.
4. [SearchMachine](../ATL/Complexity/SearchMachine.lean) uses two nested loops. Each reply contributes the implication from agreement to the corresponding target bit. The reply conjunction reports whether the candidate wins. The candidate disjunction reports existence. [FoldExecution](../ATL/Complexity/FoldExecution.lean) verifies the finite accumulator and both transfers. Even an already settled answer still consumes the remaining entries and resets both counters.
5. [WheelRead](../ATL/Complexity/WheelRead.lean) marks consumed bits without losing their values. Every reply reads one bit, even on disagreement. Overflow of the reply counter and wraparound of the stream coincide. This also handles a single full profile.
6. [RowQuery](../ATL/Complexity/RowQuery.lean) removes all distributed mask bits. [FrameQuery](../ATL/Complexity/FrameQuery.lean) erases the reply copy and retains the search answer through cleanup. A negative answer incurs cleanup too.

## Tick accounting

Write E for the product of the menu sizes in this row. D, E and the number k of players are each at most N. Fuel in the induction never enters the finite controls.

| Operation | Exact ticks or upper bound |
|---|---:|
| One comparison | Exactly 2D+2 |
| One carry including head return | At most 2D+3 |
| Reading entry j, starting at zero | Exactly 2j+6 |
| Installing or removing a mask | At most 2k(2k+2D+10) |
| Copying or erasing the menu | Exactly 2D+2 |
| Search after mask installation | At most 10(N+2)³ |
| Whole local frame call | At most 21(N+2)³ |

The [pair schedule](../ATL/Complexity/CounterPairs.lean) has E² comparisons. [SearchBounds.scheduled](../ATL/Complexity/SearchBounds.lean) supplies a bounded physical comparison and read for every scheduled pair. The two-loop proof also accounts for the advances and handoffs. This deliberately redundant route targets polynomial membership. The indexed linear-time theorem needs its own algorithm and accounting.

## Producing the input bits

[GameQuery.stream](../ATL/Complexity/GameQuery.lean) identifies the required bits with lookups at the original successor fields. [HitSchedule.each](../ATL/Complexity/HitSchedule.lean) proves a separate physical lookup for every ordinal. The assumed tape has the report immediately to the left of the original word, a fence just before the field and a blank immediately after it. The call starts at the first truth bit. It takes at most 8(N+2)² ticks, restores the fenced tape and stops one cell beyond the selected truth bit. The binary field has its actual encoded width, even for one state.

This last machine has 13 control states and 21 work symbols. The [stream generator](successor-stream.md) positions and restores both field boundaries, preserves adjacent data and appends each result. The [staged predecessor](staged-predecessor.md) reads and reverses the instruction mask and executes the frame query on an overlay. The [restoring query](restoring-query.md) prepares the adjacent vector and endpoints from the indexed stack and a selected row, and recycles the workspace. [RegionSweep](region-decision.md) assembles the full vector before overwriting its source. The individual calls alone do not supply a traversal, a stack replacement or a charged iteration of G or strong U.

The sizes of the two finite controls can be checked directly after importing ATL.

```lean
import ATL
open ATL.Complexity
example : Machine 344 72 := FrameQuery.machine
example : Machine 13 21 := HitCall.machine
```
