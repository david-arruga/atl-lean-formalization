# Explicit pointed ATL games on binary words

[Input convention](implementation-contracts.md#a-reproducible-encoding-proposal) · [Lean definitions](../ATL/Encoding/GameInput.lean) · [Progress](../PROGRESS.md#pointed-game-checkpoint)

The input to model checking specifies a finite game, a state and a formula. The representation below fixes a single language for the upper and lower bounds. It is the project's choice of encoding for the explicit model in AHK02 §§2.1 and 5.1. Succinct models require separate results.

## What the decision means

For every finite word w, `modelCheck_iff` proves that `modelCheck w = true` exactly when some concrete x has `encodeGame x = w` and the formula of x holds at its designated state under the original ATL semantics. A malformed word returns false. Use `decodeGame` to distinguish a parse failure from a valid negative instance.

For any `FiniteCGS k q p`, state and formula with decidable labels and coalition membership, `fromCGS_game` recovers the original game and `modelCheck_fromCGS` equates the answer on the emitted word with satisfaction. Labels are bits on the wire and propositions in the model. The type of the start index excludes zero states. A formula supplies an atom and the game supplies a positive player count.

## A 38-bit example

Players 0 and 1 choose from two and three actions respectively at state 0. Only state 1 satisfies p. At state 0, player 0 can force p at the next state by choosing 1. Player 1 cannot do so.

| Field | Bits | Interpretation |
|---|---|---|
| Players, atoms, states, start | 110 10 110 0 | k = 2, p = 1, q = 2, start = 0 |
| State 0 | 0 110 1110 000111 | p false, menus 2 and 3, six successors |
| State 1 | 1 10 10 1 | p true, singleton menus, self-loop |
| Formula | 011 10 000 0 | Strategic X, player 0, atom 0 |

Only the final mask changes in the negative example. The formula uses the shared signature without a second header. The [regression cases](../Audit.lean) supply the words independently of the encoder.

```lean
import ATL
open ATL.Encoding
#eval
  let bits := fun (s : String) => s.toList.map (· == '1')
  let rows := bits "11010110001101110000111110101"
  (modelCheck (rows ++ bits "011100000"), modelCheck (rows ++ bits "011010000"))
  -- (true, false)
```

## Proof structure and size

1. [Block](../ATL/Encoding/Block.lean) composes exact prefix readers. An indexed sequence visits positions in increasing order.
2. [ProfileTable](../ATL/Encoding/ProfileTable.lean) reuses the predecessor's profile enumeration. Coverage, absence of duplicates and cardinality concern profiles. Different profiles can still have equal successor values. The proof of `tableBlock_order` splits off the first player's action, then recurses on the remaining players. Thus the last player varies fastest.
3. [GameInput](../ATL/Encoding/GameInput.lean) proves exact parsing with arbitrary suffix, full consumption for standalone inputs, rejection of trailing bits and semantic correctness via `FiniteCGS.check_correct`.

Let w(q) be the positive state index width and d(s,i) the menu sizes. The row at s occupies exactly

$$
p + \sum_i (d(s,i)+1) + w(q)\prod_i d(s,i)
$$

bits. Add k+p+q+3 header bits, w(q) bits for the start and the formula payload from [binary formulas](binary-formulas.md). See `GameRow.bits_length` and `encodeGame_length`.

Before parsing the successor table, divide the remaining bit count by w(q). For each positive menu size d, replace the budget b by the integer quotient b/d. Stop on zero and require at least one entry at the end. The equivalence x ≤ ⌊b/d⌋ iff xd ≤ b proves `fits_iff` without evaluating the product at runtime. The resulting `rowCapacity` is exact for this table alone. Later rows and the formula must still parse. A 64-player test claims 2^64 entries with four bits left.

These are functional correctness and length results. The [reduction writer](transducers.md#complete-reduction) has a separate space proof. The [validated evaluator](word-evaluation.md) now checks the entire encoding before reading the table and proves polynomial event bounds. The [decision machine](decision-prefix.md) now checks the sizes and start index. A polynomial-time continuation for the remaining fields is open.
