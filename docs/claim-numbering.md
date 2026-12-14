# Numbering the reachability game

[Semantic game](machine-choice.md#verified-semantic-reduction) · [Binary format](binary-games.md) · [Open space bound](machine-choice.md#remaining-representation-and-space-proof)

For every language L in the repository's deterministic class P, [word_reduction](../ATL/Complexity/ClaimTable.lean) fixes one machine D and exponent k. For every input word w, the game in `instanceAt D k w` is turn-based. Its formula is the same encoding of ⟨⟨{0}⟩⟩F p on every input. Applying `modelCheck` to the encoded instance returns true exactly when w belongs to L.

The theorem specifies a total map on words. The [transducer model](transducers.md) and its general resource bounds are verified. A writer producing these particular bits within logarithmic work space remains open.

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
