# From original menu headers to radix requests

24 December 2026 · Phase 1 · REP-004 · Block 1857

## Contract and motivation

[The previous row machine](direct-generation.md) starts at a compiled instruction stream. It consumes prefix and suffix factors, an action, the predecessor arity, a base and a width. Its time cannot pay for finding or replicating any of them. The preparation below uses the menu headers that already occur in the explicit game. It never requests an ordinary proposal.

[LMO08, Definitions 2.1–2.3](https://arxiv.org/pdf/0804.2435#page=3) count locations and table size for explicit games, locations and all move memberships for ATSs. A move of the ATS is a set. The choices at a location must intersect in a singleton for each joint selection. [Theorem 4.2(3–4)](https://arxiv.org/pdf/0804.2435#page=18) asks for alternating bisimilarity in both directions. The cubic forward statement and the exponential converse use these structural sizes. The forward proof on page 20 gives the finer estimate $O(q^2 m)$. A compact directory shares rows and common proposals. Counting its bits does not charge each extensional membership. A repeated unary base in a request consumes time even if a different layout could share it.

Keep [both signature obstructions](arrival-wire.md#uniform-signature-obstructions) and the [whole-game compaction results](physical-compaction.md#limits-of-the-comparison). The existing cubic clock in original **bits** concerns a different pipeline. This block neither changes the reverse translation nor proves a structural upper bound. Decoding the compact target and materializing explicit sets remain distinct obligations.

## Functional extraction

[Source.split_row](../ATL/Encoding/ArrivalCommonRadixSource.lean) splits at every legal player. The prefix uses take, the suffix drops the selected player too. Both remain in list order. The unconsumed word includes the whole transition table and an arbitrary continuation. The first singleton supplies the common cell. Every singleton contributes only the marker to its inline menu. With no singleton, the common field is the empty-list literal. Nonsingletons retain all action indices in ascending order.

[Source.scan_eq](../ATL/Encoding/ArrivalCommonRadixDirectory.lean) threads the state count plus the sum of previous row degrees. The factor product and the fixed target width justify the drop on a promised row. The terminal offset fixes the domain for all delayed instructions. Source.extract_eq then consumes exactly the game prefix, including the start field. Source.link uses that result alongside the exact first halt of the already loaded dictionary machine. It supplies no physical handoff or validation of skipped table contents.

## One physical request

[Select.request](../ATL/Encoding/ArrivalCommonRadixRequest.lean) starts just after the labels. The menu tape contains every original header, the table and an arbitrary trailing word. The caller also loads unary counts $a$ and $k-a-1$, the action index $i$, row base $B$ and address width. Only the width of the final domain is physically present. The output tape may contain any continuation. These are input assumptions. Dropping the labels, constructing the counters and computing the final domain are outside this first halt.

The [selector](../ATL/Encoding/ArrivalCommonRadixSelect.lean) consumes the earlier factors, takes the first mark of the positive selected arity and encodes the remaining marks as its predecessor. It copies later factors to three stacks in parallel. Each factor has a leading tag. Each list has a terminator followed by its additive offset. The four stacks therefore contain the reversed product inputs for block count, stride, initial address and gap. A separate history restores every source bit. [Frame assembly](../ATL/Encoding/ArrivalCommonRadixFrame.lean) drains the four stacks in the opposite order, tags each bit, terminates the frame and reverses the output onto the continuation. All other stacks are blank at return.

For the prefix and suffix lists $P,S$, define $C(L)=\sum_{r\in L}(r+2)$. Let $d$ be the selected arity, $H$ the length of all menu headers and $F$ the length of the encoded cell instruction. The stack cost through restoration, including the first command bit, is

$$R=C(P)+1+(i+1)+d+C(S)+1+(B+1)+(H+1).$$

[Select.ledger](../ATL/Encoding/ArrivalCommonRadixRequest.lean) gives exactly $R+2F+3$ stack steps. The first halt is at twice that many physical ticks. In particular, the post factors increase the emitted length even though the three copies are prepared simultaneously. This is request preparation only. Execution of the prepared request belongs to RadixRow.

## Shared selection and labels

[Seek.physical](../ATL/Encoding/ArrivalCommonRadixShared.lean) starts at the same menu tape with only the player count, base and width. A positive menu opens with one mark. A zero immediately after that mark identifies a singleton. The [scanner](../ATL/Encoding/ArrivalCommonRadixSeek.lean) counts earlier non-singletons and maintains the number of unvisited players. It cannot consume a target field as a menu after the last player. On a hit it rewinds the consumed headers and enters Select at action zero. A miss restores the whole menu tape, writes the two-bit literal for false and erases the unused counters.

If $L$ header bits precede the first singleton, the shared stack cost is $2L+7$ plus its request cost. A miss costs $2H+k+B+W+7$, where $W$ is the address width. These are the two branches of Seek.ledger. [Labels.physical](../ATL/Encoding/ArrivalCommonRadixLabels.lean) enters at the first bit of the source row. A protected stack keeps the labels during the entire shared call. Prepending their commands costs an additional $3p+3$ stack steps including reading and both transfers of control and the final halt test. All three programs use finite control and fifteen binary stacks with two pulses per step.

The returned input head is at the first menu bit. The label and shared instructions precede an arbitrary output continuation. A row driver can use inline instructions as that continuation once their preparation is paid for. No theorem here moves the head from the end of one row to the next or updates the base physically.

## Reproduction

Run `lake build` first. Use `lake env lean checks/ArrivalCommonRadixDirectory.lean` for the recovered functional diagnostic and `lake env lean checks/ArrivalCommonRadixRequest.lean` for physical requests. The latter uses all three one-player arities from one to three and all 27 triples of those sizes. Each game has two rows with different labels and a nonzero starting state. For every action it tests the last live pulse, first halted pulse, restored input, output with a nonempty continuation and blank boundaries. It also compares Source.extract with a stream assembled from tape cells using actual label and shared tape output with the remaining rows as suffix. Row traversal, inline scheduling and inline literals are still functional. Run `lake env lean checks/ArrivalCommonRadixShared.lean` for direct tape and scratch checks at both entry points.
