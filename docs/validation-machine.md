# Checking the whole word and locating the program

[MC-006](../THEOREM_CATALOGUE.md#validation-and-indexing) · [Earlier row machine](row-machine.md) · [Evaluator specification](word-evaluation.md)

A canonical word encodes a pointed game and one well-formed formula. Whether that formula holds is a second question. For example, changing a coalition can reverse the semantic answer while leaving both words canonical.

## Two machines starting at cell zero

Write $N$ for the number of input bits. Both bounds concern first halt, including every malformed input. Each machine has a fixed finite control and alphabet independent of the word. The tape is indexed by integers.

| Machine | Answer | Successful configuration | Upper bound in ticks |
|---|---|---|---|
| [WordValidator.complete](../ATL/Complexity/WordValidator.lean) | GameScan.valid | Entire initial tape, head at zero | $111(N+5)^6$ |
| [ProgramMarks.complete](../ATL/Complexity/ProgramMarks.lean) | GameScan.valid | Original nonnegative symbols with a mark track, auxiliary 10 at −2 and −1, head on the first right blank | $223(N+5)^6$ |

[WordValidator.inP](../ATL/Complexity/WordValidator.lean) establishes polynomial-time membership for the image of encodeGame. The equivalence with the image comes from GameScan.valid_iff. Neither success condition is required after rejection.

### Rows

1. Read the three positive counts and the initial state. Copy the unary state count $q$ into negative cells using [BankStart](../ATL/Complexity/BankStart.lean). The copy costs at most $4(N+2)^2$ ticks. The return marker can encode a blank, so a missing row cannot destroy the cursor.
2. With $j$ units remaining, [RowBank.compatible](../ATL/Complexity/RowBank.lean) hides those cells from the field reader. The reader sees the original three counts, intervening binary data and the next row. A call costs at most $40(N+5)^4(j+2)$ ticks. In particular every successor is checked against the original $q$, even in the final row.
3. [RowIteration](../ATL/Complexity/RowIteration.lean) propagates failure or pops a unit and tests exhaustion. The last pop restores the input. [RowBlock](../ATL/Complexity/RowBlock.lean) bounds the row phase by $50(N+5)^6$ using $j≤q≤N$. Including the earlier prefix gives $66(N+5)^6$ in [GameData](../ATL/Complexity/GameData.lean).

[QueryHandoff](../ATL/Complexity/QueryHandoff.lean) identifies the exact remaining suffix. A successful game block may still be followed by an empty or malformed formula.

### One prefix tree

The query reader temporarily prepends the unary encoding of one. In the shifted layout the second count is the player count and the third is the atom count. Existing readers can therefore check masks and indices. The last zero of the atom tag doubles as a temporary stop for [AtomReader](../ATL/Complexity/AtomReader.lean). Success restores that bit.

| Tag | Payload | Required children |
|---|---|---:|
| 000 | In-range atom index | 0 |
| 001 | Negation | 1 |
| 010 | Disjunction | 2 |
| 011, 100 | Player mask for next or always | 1 |
| 101 | Player mask for until | 2 |
| 110, 111 | Reserved, reject | — |

Start with one pending tree. On a successful token of arity $d$, push $d$ units and pop one. Thus $j+1$ pending trees become $j+d$. This order lets a single pop detect exhaustion for every arity. [TreeCycle](../ATL/Complexity/TreeCycle.lean) compares the finite loop with the recursive scanner. Each successful token consumes at least three bits. Fuel belongs to the proof of agreement. The machine tests the actual blank when the counter empties. Premature end and extra trees both reject.

On the extended word of length $N+2$, [TreeReader](../ATL/Complexity/TreeReader.lean) costs at most $42(N+5)^5$. [QueryReader](../ATL/Complexity/QueryReader.lean) includes setup, rewind and erasure in $45(N+5)^5$. Adding the game phase and rounding up gives the first bound above.

## From validation to execution

[CanonicalDecision.membership_iff](../ATL/Complexity/CanonicalDecision.lean) reduces the remaining obligation to one polynomially bounded machine on all canonical inputs. In one direction restrict a total decider. In the other, run validation, reject on failure and call the promised machine on the restored configuration. Alphabet enlargement allows different work symbols. No behavior of that second machine is needed outside the image. [EvalContract.summary](../ATL/Complexity/EvalContract.lean) justifies using the unguarded frame and instruction computation under this promise.

For a concrete next step, [BitTrack](../ATL/Complexity/BitTrack.lean) doubles the twelve tape symbols. Projecting away the Boolean track preserves simulated calls tick for tick. Each new mark costs one stationary tick. [ProgramIndex.call](../ATL/Complexity/ProgramIndex.lean) includes a second game traversal and a marking pass on canonical words within $112(N+5)^6$ ticks. Adding the first validation gives the second bound above.

[ProgramMarks.marked_iff](../ATL/Complexity/ProgramMarks.lean) characterizes the marks at **all integer addresses**. [OpPositions](../ATL/Complexity/OpPositions.lean) proves strict order and correct decoding. [ProgramIndex.loaded](../ATL/Complexity/ProgramIndex.lean) relates reading at those addresses in descending order to the reverse instruction list produced by load. This is a list equality. The [reverse execution proofs](reverse-execution.md) now realize the physical backwards scan and two Boolean operations. The [initial-state test](atom-selection.md) now has a quadratic bound. The [dual index](row-index.md) adds row navigation. The [local predecessor](predecessor-machine.md) still needs frame preparation and strategic sweep composition.

## Reproducible diagnostic

[ValidationMachine](../checks/ValidationMachine.lean) constructs its fixtures from literal bits and counts transitions until the first answer. On success it checks the cursor and every visited cell. For the two 38-bit words, the 29-bit game prefix is identical. The fields are 01110 or 01101 followed by 0000. In both cases the marked positions in descending order are 34 and 29. Both validators accept. The reference model checker returns true for the first coalition and false for the second. See the [run record](../PROGRESS.md#validation-checkpoint) for measured ticks and the scope of the tests.
