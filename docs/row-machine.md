# A complete row on the original decision tape

[Earlier prefix and counter proofs](decision-prefix.md) · [Research decisions](research-decisions.md#why-simulate-a-gap) · [Reproduction](../PROGRESS.md#complete-row-checkpoint)

## What is decided?

Let $N$ be the length of the original binary word. The machines use a fixed finite control and one two-way integer tape. The bounds below count actual transitions to the first halt. Successful runs leave the entire tape unchanged and the head on the first unread bit or the right blank. Failure is terminal and does not promise cleanup.

| Machine | Accepted prefix | Time on every word |
|---|---|---|
| [WidePrefix.complete](../ATL/Complexity/WidePrefix.lean) | Three positive sizes, an in-range start and **one** complete row, for arbitrary state count | $56(N+5)^4$ |
| [SmallPrefix.complete](../ATL/Complexity/SmallPrefix.lean) | The same header with one or two states and **all** their rows | $33(N+4)^2$ |

[WideHandoff.exact_parse](../ATL/Complexity/WideHandoff.lean) identifies the first language by the exact bits of a canonical row. It includes the valuation, the positive action counts and a legal successor index for every joint move. On a valid input this is row zero regardless of the pointed state. The remaining suffix contains rows 1 through $q-1$ and the query. A rejection implies rejection by the reference model checker.

[SmallExact.exact_parse](../ATL/Complexity/SmallExact.lean) identifies the second language. The machine selects one or two rows by inspecting the input. After the first two headers the only legal combinations of size and start are `100`, `1100` and `1101`. Larger games are outside this language. Rejection by this machine alone cannot rule out a valid larger game.

Both machines allow arbitrary trailing bits, including no query at all. For example, `10 10 10 0 1 10 0` passes both checks but has no formula. With three states, `10 10 1110 00 0 10 00` passes the first check and fails the second. The first machine has no reason to reject the absence of later rows at this stage.

## Inserting and removing the frame

The [earlier table loop](decision-prefix.md#successor-tables-with-prepared-boundaries) assumed two marker cells. In the actual encoding there is no space between the last valuation bit, the directory of action counts and the successor table. Overwriting either adjacent bit could change the answer.

1. [TapeInsert](../ATL/Complexity/TapeInsert.lean) writes a marker, carries the displaced bit in its control until the blank and returns. Inserting before $W$ bits takes $2W+2$ ticks. [TapeDelete](../ATL/Complexity/TapeDelete.lean) carries a blank back from the right and removes the cell in $2W+3$ ticks. The [round trip](../ATL/Complexity/TapeSplice.lean) restores the original address and tape even at the empty suffix.
2. [MenuPadding](../ATL/Complexity/MenuPadding.lean) inserts two ordinary zeros before the directory. The counted menu reader still sees binary input. On success a stop is inserted immediately after the directory. No positive unary menu contains adjacent zeros, and each starts with a one. Moving left, [MenuSearch](../ATL/Complexity/MenuSearch.lean) therefore encounters the inserted pair first. It converts the right zero to the guard and returns to the stop. This also works when the valuation ends in zeros.
3. [MenuFrame](../ATL/Complexity/MenuFrame.lean) includes the insertion and validation costs. The tape now has **three** additional cells, consisting of a spare zero, the guard and the stop. Between the guard and the stop the mixed-radix counter occupies the directory itself.
4. The table loop marks each visited bit reversibly. [GuardRemoval](../ATL/Complexity/GuardRemoval.lean) removes the stop, guard and spare zero in that order. The moving marks preserve the boundary of the unread suffix. [VisitRestore](../ATL/Complexity/VisitRestore.lean) crosses the raw directory and restores the visited bits. There is at least one such bit since every menu is positive and the minimum index width is one. [FrameExit](../ATL/Complexity/FrameExit.lean) proves the exact final tape and head.

## Reusing the index comparison

The original [start check](../ATL/Complexity/StartIndex.lean) expects the index immediately after the state count. For a successor there can be an arbitrary interval between them. The interval includes the start, earlier rows if present, the valuation, temporary boundaries, counter digits and previously checked successors.

[GapTape](../ATL/Complexity/GapTape.lean) interprets this situation as a virtual tape with an interval of $G$ cells omitted. If $c$ is the cut directly after the state count, the physical address of virtual position $i$ is

$$
A(i) = \begin{cases} i & i<c, \\ i+G & i\ge c. \end{cases}
$$

The hidden cells retain their data. A visible write at $A(i)$ implements precisely a virtual write at $i$. [GapControl](../ATL/Complexity/GapControl.lean) triples the states of the simulated machine. A transition performs its write and movement, then a directional scan skips hidden data and resumes on the next visible cell. A stationary transition resumes at once after a single control tick. [GapSimulation.call](../ATL/Complexity/GapSimulation.lean) transfers both answers and bounds the new time by the old time multiplied by $G+2$. The simulator has no parameter in its control for the cut, the width or the hidden data.

The concrete alphabet adds five hidden values, one for each input bit and each of the three original work symbols. The blank stays visible. [AlphabetLift](../ATL/Complexity/AlphabetLift.lean) embeds the earlier machines without changing their tick counts. [FieldEntry](../ATL/Complexity/FieldEntry.lean) actually constructs the interval by walking left to the blank, skipping the three unary headers and recoding data through the stop and visited bits. [GapIndex](../ATL/Complexity/GapIndex.lean) then checks width and numeric range, including missing bits. [FieldExit](../ATL/Complexity/FieldExit.lean) marks exactly the newly consumed bits and restores the hidden interval. It returns one cell before the stop for the carry.

## Why the time remains polynomial

[WideField](../ATL/Complexity/WideField.lean) bounds one field by $20(L+2)^3$, where $L$ is the length including the temporary cells. [WideLayout](../ATL/Complexity/WideLayout.lean) proves $L=N+3$. The interval does not grow the physical word further. A successful field consumes at least one bit before the next iteration. [WideCycle](../ATL/Complexity/WideCycle.lean) consequently needs at most $N+1$ attempts even on a short payload advertising an exponential number of profiles. The product occurs in the specification, never as an unconditional loop bound.

[WideRow.reads](../ATL/Complexity/WideRow.lean) combines the valuation, preparation, iteration and cleanup in $40(N+5)^4$ ticks. The original header and start check costs at most $16(N+2)^2$. The stated first-halt bound follows by addition and a conservative enlargement. For the one-bit branch, direct bit checks avoid the simulated interval. Each row costs at most $16(N+4)^2$ ticks and at most two rows are required.

## Remaining obligation

The general row theorem accepts any binary gap after the three headers. This allows application at a later row once a machine establishes the cursor. A fixed number of repetitions does not implement a count taken from the input. A uniform loop must keep the original state count intact during every field comparison, detect completion, and restore its own working data. Query validation and the evaluator still require machine-time proofs. These are local results toward MC-006. The separate indexed bound in MC-005 has a different cost model.

### Candidate row loop for the next block

The [compatibility diagnostic](../checks/RowCountdown.lean) checks one row with a supplied countdown. Reserve the negative cells immediately before cell zero for a unary countdown. With $j$ units left, put the units at addresses $-j$ through $-1$. Consider [GapSimulation.call](../ATL/Complexity/GapSimulation.lean) with cut zero, width $j$ and one additional hidden value. Translate the expanded tape by $j$ using [TapeShift.translate](../ATL/Complexity/TapeShift.lean). A nonnegative virtual address $i$ then maps to $(i+j)-j=i$. Virtual position $-1$ maps to $-j-1$, the blank just before the countdown. This lets the row machine keep its original view even when it rewinds to the left blank.

[RowCountdown.compatible](../checks/RowCountdown.lean) proves both branches on that layout in at most $40(N+5)^4(j+2)$ ticks. Success preserves the negative region as well as the entire input and gives the correct nonnegative cursor. The theorem quantifies over any supplied $j$, including zero. It does not assert that a run was initialized with $q$ or that it stops after $q$ calls.

The next construction must initialize the countdown from the positive state header, return to the row cursor, remove the leftmost remaining unit and recognize exhaustion. Include an empty suffix at every boundary. There is no need to restore a failed call, but the successful last call must remove the entire auxiliary region and return to the exact formula cursor.
