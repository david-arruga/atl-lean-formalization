# Numbering the reachability game

[Semantic game](machine-choice.md#verified-semantic-reduction) · [Binary format](binary-games.md) · [Log-space writer](transducers.md#complete-reduction)

For every language L in the repository's deterministic class P, [word_reduction](../ATL/Complexity/ClaimTable.lean) fixes one machine D and exponent k. For every input word w, the game in `instanceAt D k w` is turn-based. Its formula is the same encoding of ⟨⟨{0}⟩⟩F p on every input. Applying `modelCheck` to the encoded instance returns true exactly when w belongs to L.

The theorem specifies a total map on words. The [transducer model](transducers.md) and its general resource bounds are verified. [ChallengeBlock.complete](../ATL/Complexity/ChallengeBlock.lean) proves exact emission within logarithmic work space.

## State and action order

[Numbering](../ATL/Complexity/Numbering.lean) pairs an encoder into a bounded natural type with a decoder and proves both inverse laws. Sums concatenate blocks. Products assign index ny+x to a pair with left index y and right index x of range n. Division and remainder are used only when a valid product index exists. Thus a zero-size challenge block needs no default state.

Let r count controls, a count extra work symbols and H be the time horizon. Define W = 4(H+1), B = 3+a, C = B(1+r) and D = C³. A cell consists of a symbol and either no control or one control. The symbol order is blank, input 0, input 1, then work symbols. A triple lists left, center and right. In each product the rightmost coordinate varies fastest.

| Block in [ClaimIndex](../ATL/Complexity/ClaimIndex.lean) | States | Owner | Choices per state |
|---|---:|---|---:|
| Root, index 0 | 1 | Player 0 | WBr |
| Win and Lose, indices 1 and 2 | 2 | Player 0 | 1 |
| Claims in time, position, cell order | A = (H+1)WC | Player 0 | D |
| Challenges in predecessor time, position, triple order | J = HWD | Player 1 | 3 |

The nonowner has one action. Challenge actions 0, 1 and 2 select the left, center and right premises respectively. Invalid proposals retain their own indices even when they all lead to Lose. At time zero all D proposals go to the same sink, chosen by the initial cell test.

## Ordered claim rows

[ClaimRows](../ATL/Complexity/ClaimRows.lean) refines the [pair traversal](transducers.md#pair-traversal). For time $i$, address $j$ and cell code $x$, let $q=Wi+j$. The claim ID is

$$
3+Cq+x,\qquad 0\le q<(H+1)W,\quad 0\le x<C.
$$

The first three IDs belong to Root, Win and Lose. Increasing the cell code first and the pair number second gives exactly $A=(H+1)WC$ rows, from ID 3 through ID $3+A-1$. The inverse numbering recovers both coordinates of the cell block from the local offset. The theorem `claim_iff` characterizes the interval by the existing state decoder. When $H=0$ the interval ends at the end of the game because the challenge block is empty.

For example, one control, no extra work symbols and $H=1$ give eight addresses and six cell values. Pair 0 occupies IDs 3–8. Pair 1 occupies 9–14. The last pair occupies 93–98. The first challenge is 99.

All cell codes at a fixed pair ask for the same optional input symbol. At time zero this is the bit at address $j$, if present. At positive times no read is needed. The theorem `dispatch` connects this common result to the silent lookup routine at each verified pair entry. The theorem `writeBlock_eq` proves that using a single shared probe per pair gives the same consumer result as visiting the canonical claim rows in order. It applies to order-sensitive consumers, including bit accumulation.

The list of IDs and the unrestricted consumer specify the order. The transducer proof establishes the same order within its work-space bound.

## Ordered challenge rows

[ChallengeRows](../ATL/Complexity/ChallengeRows.lean) uses the predecessor time already stored in the challenge. There are $H$ such times, $W$ addresses and $D=C^3$ triples per address. For $q=Wi+j$ and triple code $x$, the global ID is

$$
3+A+Dq+x,\qquad 0\le q<HW,\quad 0\le x<D.
$$

These $HWD$ IDs fill the rest of the table. At $H=0$ the interval is empty and the row consumer keeps its incoming value. In the preceding example $H=1$, $W=8$ and $D=216$. The 1,728 challenges occupy IDs 99 through 1,826 inclusive.

The label is false and the player menus have sizes 1 and 3. For a stored triple $(l,c,r)$ the owner chooses among three claims in this order.

| Action | Time | Address | Cell |
|---|---|---|---|
| 0 | $i$ | Circular predecessor of $j$ | $l$ |
| 1 | $i$ | $j$ | $c$ |
| 2 | $i$ | Circular successor of $j$ | $r$ |

Even at predecessor time zero the challenge needs no input read. Its task is to select a premise. The corresponding claim handles the input check.

The theorem `all_indices` concatenates Root, Win and Lose with the two ordered blocks and obtains the full state range. The theorem `writeRows_eq` proves that this traversal produces the canonical consumer result for any initial value and bit consumer. The table excludes the surrounding headers, root index and formula suffix. The bounded implementation proves equality with the same canonical word.

## Why truth is preserved

The generic [bisimulation theorem](../ATL/Complexity/ClaimTable.lean) relates each table index to the state it decodes. Labels agree by construction. Encode a coalition move component by component. Any completing joint action in the table decodes to a compatible joint action in the original game, with related successor. The inverse direction uses the reverse indexing operations. The two inverse laws ensure compatibility before the other agents choose.

Consequently `numbered_satisfies` preserves every original ATL formula at every state. The reduction specializes this result to the root and the fixed formula, then applies the binary decision theorem and the circular simulation.

## Exact counts

[ClaimSize](../ATL/Complexity/ClaimSize.lean) counts joint profiles with multiplicity using the existing `FiniteCGS.transitionCount`. With q states, m entries and b = indexWidth(q), the results are

$$
q=3+A+J,\qquad m=WBr+2+AD+3J.
$$

A row with d choices uses one truth bit, d+3 bits for the two unary menus and db successor bits. The three global headers occupy q+6 bits. The initial state uses b bits. The fixed formula tree uses 23 bits, including the tautological guard of strong until. Hence the complete binary word has length

$$
29+5q+b+m(1+b).
$$

For a single initially halted control, no work symbols and H = 0, these formulas give 27 states, 5,198 entries and 31,357 bits. The [regression cases](../Audit.lean) exercise both answers on that boundary. The automatic polynomial clock for exponent zero on the empty word instead chooses H = 1, giving 1,827 states, 25,946 entries and 320,527 bits.

## Sequential emission

The [stream specification](../ATL/Complexity/ClaimAccess.lean) accepts a consumer that updates its state on each bit. The theorem `stream_eq` quantifies over every consumer and initial state. The result is exactly a left fold over the original encoded word. A counting consumer needs only a running total. The list collector in `streamedWord_eq` deliberately retains the output to state word equality.

1. Compute the horizon from the input length and the fixed exponent. Emit the unary headers for two players, one atom and the state count. Emit the initial index in the fixed state width.
2. Visit state indices in increasing order. For each state, emit its truth bit followed by both menu sizes in player order.
3. Visit the owner's choices in increasing order. Each visit emits one successor, most significant bit first. The proof of [owner_order](../ATL/Complexity/OwnerOrder.lean) projects the lexicographic profile list onto the owner's coordinate. When player 0 owns the state, the inner loop is a singleton. When player 1 owns it, the outer loop is a singleton. Neither case removes equal successor values.
4. Append the fixed 23-bit query. The [field proof](../ATL/Encoding/Fields.lean) relates direct binary emission to the canonical index writer. The [loop proof](../ATL/Complexity/ClaimStream.lean) uses range lists only as specifications.

The only row-specific dependency on the input contents is the initial-cell test. For a time-zero claim at position i, the row can use one lookup of input bit i, with blank on an out-of-range lookup. The initial head is at zero even on empty input. Other rows need no input bits after the length is known. The proof of `step_probe` replaces the whole seed by a board containing the requested value at every position and shows that this row's transition is unchanged. This replacement is local to the row.

### Counter bounds and proof boundary

Let R be the root menu size, D the number of triples and W the tape width. The [counter proof](../ATL/Complexity/ClaimCounters.lean) bounds the row count, owner loop limit, both menu sizes and requested positions by 2q+R+D+3+W. The second copy of q reserves [a marker bit](transducers.md#preparing-the-index-marker) for binary indices. For fixed machine and exponent, this ceiling is polynomial in m+2 for input length m. A fixed multiple of floor(log₂(m+2)) bits suffices even for terminal counter values.

The theorem `measured_capacity` relates this budget to the actual digits of the [length register](transducers.md#input-length-from-blank-tape). For d digits, the inequality m < 2ᵈ implies floor(log₂(m+2)) ≤ d+1. Thus c(d+1) bits suffice for each numeric counter, even on empty input. This width is at most 3c floor(log₂(m+2)). The factor c depends only on the source machine sizes and exponent.

These statements describe numeric ranges. The abstract consumer is unrestricted. A lookup can require a rescan of the read-only input. Neither Lean list operations nor arbitrary natural-number arithmetic are unit instructions of the [transducer](transducers.md). The [complete reduction](transducers.md#complete-reduction) accounts for temporary storage and head movement by counting every visited work cell.
