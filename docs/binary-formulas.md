# Binary formula inputs

[Scope](../SCOPE.md) · [Player support](player-support.md) · [Encoding contract](implementation-contracts.md#a-reproducible-encoding-proposal) · [Proof roadmap](../ROADMAP.md)

The project uses the following binary representation for its decision languages. This is a repository convention. The mathematical semantics and the classical six-constructor syntax remain unchanged. The proofs below cover arbitrary finite bit strings. The [pointed game format](binary-games.md) shares this tree encoding. Reader and writer running times remain open.

## Layout

An input contains two unary headers and one formula tree in prefix order. The first header specifies the player count or namespace width k. The second specifies the number of atoms p. Each header for n is n ones followed by a zero. The end of the tree must be the end of the input.

| Tag | Constructor | Data after the tag |
|---|---|---|
| 000 | Atom | An index in the range from 0 to p−1 |
| 001 | Negation | One tree |
| 010 | Disjunction | Left tree, then right tree |
| 011 | Strategic X | Mask, then one tree |
| 100 | Strategic G | Mask, then one tree |
| 101 | Strategic strong U | Mask, guard tree, then target tree |
| 110 and 111 | Reserved | Always rejected |

A mask contains k bits in increasing player order. Its first bit belongs to player zero. An index below b has the least positive width n such that $b \le 2^n$. The most significant bit comes first. The reader rejects an index outside the bound even when the bit width is correct. With p = 3, 10 means atom 2 and 11 is invalid. With p = 1, an atom still consumes one index bit and only 0 is legal. The grammar forces at least one atom leaf, so no complete formula can have p = 0.

The [regression example](../Audit.lean) encodes the following formula, using two player positions and three atoms.

$$
\langle\!\langle\{0\}\rangle\!\rangle
\bigl((\langle\!\langle\{1\}\rangle\!\rangle G p_2)
\ U\ (\neg p_1 \lor \langle\!\langle\{0,1\}\rangle\!\rangle X p_0)\bigr)
$$

The 43 bits below are grouped into headers, tags, masks and indices for reading. Spaces have no representation.

```text
110 1110 101 10 100 01 000 10 010 001 000 01 011 11 000 00
```

The example checks the encoder against a literal string, then decodes that string. This tests the chosen bit order independently of whether encoder and reader agree with each other.

## What the proofs guarantee

| Module | Key statements |
|---|---|
| [Fields](../ATL/Encoding/Fields.lean) | `indexWidth_le_iff` proves minimal positive width. The header, index and mask readers characterize their exact input prefixes. |
| [Formula](../ATL/Encoding/Formula.lean) | `readTree_iff` preserves an arbitrary suffix and rules out any other representation. `putTree_length` gives the exact [payloadBits](../ATL/Satisfiability/CTLReduction.lean) count. `ctl_payload_length` specializes it to the one-player CTL translation. |
| [FormulaInput](../ATL/Encoding/FormulaInput.lean) | `readFormula_iff` also recovers the headers. `encodeFormula_prefix` proves prefix freedom across signatures. `decodeFormula_iff` and `decodeFormula_none_iff` characterize complete success and failure. |
| [Tight](../ATL/Satisfiability/Tight.lean) | `compact_exact` proves that every named player has a distinct position and no outsider remains. `compact_iff` includes the empty-support case. |
| [FormulaLanguages](../ATL/Encoding/FormulaLanguages.lean) | Each decision is specified by existence of an encoding satisfying the corresponding mathematical predicate. `invalid_rejected` rules out malformed words in all five decisions. |
| [SignatureWords](../ATL/Encoding/SignatureWords.lean) | The two support transformations preserve the indicated answers on every word. `mapFormula_lengths` bounds their output and raw negation. |
| [Validity](../ATL/Encoding/Validity.lean) | A total transformation between fixed-player validity and the complement of satisfiability preserves membership in both directions, including on malformed inputs. |

The reader uses one third of the remaining word length, rounded down, as its initial recursion limit. Each child receives one less than the parent's budget. Siblings are parsed in sequence with the same depth budget. Every tree has at least three bits per node. The proof of successful reading therefore applies even when the suffix is empty. The reverse implication holds for **every** recursion limit, so an exhausted budget can never create a spurious tree. These are mathematical proofs of total parsing and exact reconstruction. A bound on recursion depth by itself is insufficient to establish running time.

## Five decisions on words

All functions here use `ATL.Encoding.Word`, a list of Booleans. A failed parse always returns false. Use `decodeFormula` separately to distinguish syntax errors from semantic answers.

| Function | Interpretation on a parsed word |
|---|---|
| `suppliedSAT w` | Use exactly the declared positive player carrier, even if some players never occur in a mask. |
| `fixedSAT k w` | As above, and the declared count must equal k. |
| `tightSAT w` | Use exactly the named players. Empty support has no positive tight witness. |
| `generalSAT w` | Allow arbitrary additional players. One fresh position suffices, even if the namespace already contains unused positions. |
| `fixedValid k w` | Require a positive matching signature and truth at every state of every finite table over that signature. |

The [tight tape machine](machine-choice.md#tight-satisfiability) validates the original word and computes one list of players for the entire formula. It selects those columns in every mask, in order. Renumbering children independently could conflate two players. The general implementation shifts every old mask one position and inserts false at position zero. It need not construct the witness models used in the [support theorem](player-support.md).

For a complete input of length B with t strategic occurrences, compacting produces at most B bits. Adding an outsider produces exactly B + 1 + t bits. Negating the tree produces exactly B + 3 bits. The length of a complete word includes both headers. The total syntax functions map a malformed word to the empty word. The [general tape machine](machine-choice.md#general-satisfiability) may instead pass a malformed stream to the supplied solver, which rejects it. The two routes agree on the decision.

### Validity and malformed words

Direct complementation accepts parse failures. The fixed validity decision therefore checks the signature and the parse before negating the SAT answer on the negated formula.

For a total reduction, `negateOrTruth k` instead emits a valid tautology on a failed parse or a mismatched signature. It emits ordinary negation on a matching input. Write r for this transformation. For each positive k and every word w the library proves

- `(!fixedSAT k w) = fixedValid k (r w)`
- `fixedValid k w = !fixedSAT k (r w)`

The same fallback works both ways because the tautology is valid and satisfiable. The output length is bounded by the maximum of B + 3 and k + 17. [Complement closure](../ATL/Complexity/Decision.lean) is proved separately. [Fixed-player validity is EXPTIME-complete](machine-choice.md#finite-validity) by a direct writer. A clock for this generic fallback is a separate question.

## Independent finite check

For each length from zero through 18, the Lean reader and a separate recurrence agree on two counts. The first counts all complete syntactic representations and the second counts those with a positive player header. Among 524,287 words there are 1,092 and 674 respectively. These counts do not test satisfiability. They are diagnostics alongside the general proofs.

Save the following as a temporary Lean file and run `lake env lean` on it after building the library.

```lean
import ATL.Encoding.FormulaInput
open ATL.Encoding

def countWords (n : Nat) : Nat × Nat := Id.run do
  let mut total := 0
  let mut positive := 0
  for i in [:2^n] do
    let bits := (List.range n).map fun j => i.testBit j
    if let some x := decodeFormula bits then
      total := total + 1
      if x.players > 0 then positive := positive + 1
  return (total, positive)

#eval (List.range 19).map countWords
```

The Python 3 recurrence counts syntax trees directly. Multiplying by the number of masks accounts for independent coalition choices. The two binary cases sum over all divisions of the remaining payload between the children.

```python
def counts(limit):
    total = [0] * (limit + 1)
    positive = total.copy()
    for k in range(limit + 1):
        for p in range(1, limit - k - 1):
            header = k + p + 2
            atom = 3 + max(1, (p - 1).bit_length())
            masks = 2 ** k
            trees = [0] * (limit + 1)

            def unary(n):
                return trees[n] if n >= 0 else 0

            def binary(n):
                return sum(trees[i] * trees[n-i] for i in range(n+1))

            for n in range(1, limit - header + 1):
                trees[n] = (p if n == atom else 0)
                trees[n] += unary(n-3) + binary(n-3)
                trees[n] += masks * (2 * unary(n-3-k) + binary(n-3-k))
                total[header+n] += trees[n]
                if k > 0:
                    positive[header+n] += trees[n]
    return list(zip(total, positive))

print(counts(18))
```

Both outputs, with line breaks normalized, are

```text
[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
 (1, 0), (3, 1), (3, 3), (9, 3), (17, 7), (17, 17), (44, 21),
 (68, 30), (86, 71), (189, 112), (301, 175), (354, 234)]
```
