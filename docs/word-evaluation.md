# Explicit ATL evaluation on binary words

[Input format](binary-games.md) · [MC-006](../THEOREM_CATALOGUE.md#model-checking) · [Indexed alternative](model-checking-plan.md) · [Verification](../PROGRESS.md#word-evaluation-checkpoint)

## What is proved

[FlatEval.correct](../ATL/Encoding/FlatEval.lean) proves that `FlatEval.check w = modelCheck w` on **every** binary word. The implementation first validates the whole word. It then builds a directory of rows, reads the formula as a sequence of instructions and executes them on stored truth vectors. A transition query reads one index from the original row. [FlatEval.cost](../ATL/Encoding/FlatEval.lean) distinguishes invalid input from a valid negative answer.

Write $N$ for the bit length. On a valid input, let $q$ count states, $k$ players, $m$ full transition entries with multiplicity and $L$ formula occurrences. These quantities refer to the explicit game, even when many entries name the same successor.

| Quantity | Verified upper bound | Evidence |
|---|---:|---|
| Attempted fields during validation | $N+1$ on arbitrary words, $N$ on valid ones | [GameCost](../ATL/Encoding/GameCost.lean) |
| Instructions on valid input | Exactly $L$, with $3L≤N$ | [Instructions](../ATL/Encoding/Instructions.lean), [WordBounds](../ATL/Encoding/WordBounds.lean) |
| Truth bits in the live evaluation stack between instructions | $Lq≤N^2/3$ | [StackBounds](../ATL/Encoding/StackBounds.lean), [boundaries](../ATL/Encoding/WordBounds.lean) |
| Predecessor sweeps | $Lq≤N^2/3$ | [RegionEval](../ATL/Encoding/RegionEval.lean) |
| Transition probes | $Lqm≤N^3/3$ | [WordBounds](../ATL/Encoding/WordBounds.lean) |
| Side-list entries, including intermediate suffixes, under the construction schedule | $2(k+1)mLq≤4N^4/3$ | [ProfileCost](../ATL/Encoding/ProfileCost.lean), [SweepSchedule](../ATL/Encoding/SweepSchedule.lean) |
| Forward prefix lengths for a sequence of at most the reported number of probes | $N^4/3$ | [WordAddress](../ATL/Encoding/WordAddress.lean), [ProbeBudget](../ATL/Encoding/ProbeBudget.lean) |

The last two rows bound separate accounting models. They count entries and distances. Elapsed time depends on how the operations are implemented. The stack bound excludes the instruction list, directory, counters and temporary storage inside an instruction.

## Reading a report

The [38-bit example](binary-games.md#a-38-bit-example) lets player 0 force the next state to satisfy the atom. Player 1 cannot do so. The third input below appends an extra zero to the first one.

```lean
import ATL.Encoding.FlatEval
open ATL.Encoding
def bits (s : String) : Word := s.toList.map (· == '1')
def game := bits "11010110001101110000111110101"
#eval FlatEval.compute (game ++ bits "011100000")
#eval FlatEval.compute (game ++ bits "011010000")
#eval FlatEval.compute (game ++ bits "0111000000")
```

All three scans attempt 19 fields. The first report has value true and five probes. The second has value false and four probes. Both run two instructions and one sweep. The third produces `none` because the trailing bit invalidates the word. The difference in probe counts comes from short-circuiting. At state 0, player 0 needs one failing reply followed by three successful replies. For player 1 each of the three proposals fails on its first reply. The single move at state 1 contributes one additional probe to either sweep.

## Why validation comes first

The [word-size proof](../ATL/Encoding/GameBounds.lean) identifies the product of menu sizes with the number of encoded entries. Each entry consumes at least one bit, even at $q=1$. The sum of the three unary header lengths, the initial index width, $m$ and the formula payload therefore fits within $N$. Positive menus give $q≤m$. These inferences apply **after** successful decoding.

A malformed row can declare 64 binary menus and provide only four successor bits. Building the profile list first would request $2^{64}$ entries. [MenuScan](../ATL/Encoding/MenuScan.lean) instead divides the remaining capacity by each positive factor before recursing. Each multiplication on the return path stays within the budget passed to that call. [RowScan](../ATL/Encoding/RowScan.lean) checks capacity again after consuming the menus. It then validates each index, including unused binary codes when the state count is not a power of two. [Skip.table](../ATL/Encoding/Skip.lean) proves that this flat loop consumes precisely the table of the dependent decoder.

[TreeScan](../ATL/Encoding/TreeScan.lean) starts with one missing tree. A token of arity $d$ removes one pending tree and adds $d$. It consumes at least three bits. Thus the sum of pending trees and remaining bits decreases by at least two. The proof interprets each residual obligation as an ordered forest. Finishing with leftover bits or unfinished subtrees fails. [GameScan](../ATL/Encoding/GameScan.lean) connects the complete pass to canonical decoding.

[ScanCost](../ATL/Encoding/ScanCost.lean) and [RowCost](../ATL/Encoding/RowCost.lean) count attempts at positive headers, row masks, indices and syntax tokens. One syntax token includes its mask or atom index when present. A successful read pays for its attempt with at least one consumed bit. A failed last read may occur on an empty suffix. Capacity decisions, end tests, list lengths and arithmetic do not count as additional field attempts.

## From bits to truth regions

The [instruction loader](../ATL/Encoding/Instructions.lean) pushes operators while reading the prefix payload. Reversing prefix order executes the right child first. At a binary instruction the top two reports are consequently in left, right order. For strong until, swapping them would interchange the guard and goal. On a single self-loop satisfying $p$, the guard $¬p$ and goal $p$ give immediate success. Exchanging the operands gives failure.

[RegionStack.compiled](../ATL/Encoding/RegionStack.lean) proves the result with an arbitrary underlying stack. Every prefix succeeds on compiled input. [RegionPass](../ATL/Encoding/RegionPass.lean) stores a vector of predecessor answers and probe counts for the sweep, then applies the Boolean gate. The one-state search short-circuits on replies and choices. Summing its bound over the states costs at most $m$ probes per sweep. X uses one sweep. G starts from all states, U from the goal region, and each runs exactly $q$ sweeps. Boolean operators use none. [RegionEval.semantic](../ATL/Encoding/RegionEval.lean) proves the resulting bit at every state against the original strategy semantics.

[WordEval](../ATL/Encoding/WordEval.lean) first gives a reference implementation with the ordinary row reader. Its temporary game record carries a dummy atom because the game type includes a formula. Replacing the formula field leaves every instruction unchanged. The actual program comes from the word's remaining payload. [FlatEval.same_measure](../ATL/Encoding/FlatEval.lean) transfers the **entire** report to a directory that skips the successor blocks instead of decoding them eagerly.

For menu sizes $d_i$ and move digits $j_i$, [ProfileRank](../ATL/Encoding/ProfileRank.lean) starts from zero and updates $a$ to $ad_i+j_i$ in player order. The proof identifies the resulting value with the profile's position in the canonical enumeration. [FlatTable](../ATL/Encoding/FlatTable.lean) multiplies the rank by the index width. It proves exact readback in the presence of any trailing suffix. The default destination used to totalize the directory lookup cannot be reached on a validated word. Calling the directory reader alone on arbitrary bits would lose this guarantee.

[WordAddress](../ATL/Encoding/WordAddress.lean) also locates the field from the start of the entire encoding. For any list of requests up to the report's probe count, the forward distances to the ends of the requested fields sum to at most $N$ times that count. The same envelope applies to the number of move digits. This argument neither materializes an execution log nor pays for calculating addresses or repositioning a tape head.

## Why the two upper bounds remain separate

[AHK02, Theorem 5.2](../BIBLIOGRAPHY.md#ahk02) gives the PTIME classification and a fine bound in the paper's size convention. [LMO08, Theorem 3.1](../BIBLIOGRAPHY.md#lmo08) restates the classification for explicit structures. The binary format, counters and program here are repository constructions.

The independent Lean diagnostic [SweepSeparation](../checks/SweepSeparation.lean) proves an exact family. Take $q≥1$ self-loops, one player, one available action at every state and a true atom everywhere. The fixed query is the grand coalition's G of that atom. There are $m=q$ entries and $L=2$ nodes. Even though the initial safety region is already stable, the implemented schedule makes exactly $q^2$ probes. For each natural constant $c$, choosing $q=2c+1$ exceeds $cmL$. This separates this implementation from the [indexed worklist target](model-checking-plan.md). It gives no lower bound for other ATL algorithms.

For MC-006 the [whole-word validator](validation-machine.md) now pays for malformed inputs and restores valid inputs. The marking machine prepares instruction boundaries. The [execution driver](reverse-execution.md) now navigates the marks and handles negation and disjunction on a physical stack. A [shared selector](atom-selection.md) handles labels within rows and final readout. The [row index](row-index.md) supplies inter-row navigation. The [staged query](staged-predecessor.md) transports the [generated stream](successor-stream.md) to the [physical row query](predecessor-machine.md). The [restoring query](restoring-query.md) prepares its own report and markers and returns to the opcode. The [region machine](region-decision.md) performs simultaneous updates, decides the X fragment and executes a local q-round loop. [FullDecision](explicit-completeness.md) adds strong U preparation and dispatches all six constructors. The event bounds alone do not account for these ticks.
