# Physical compaction of arrival dictionaries

23 December 2026 · REP-004 · Blocks 1841–1846

[Comparison with LMO08](arrival-wire.md#comparison-with-lmo08) · [Wire format](arrival-wire.md#sharing-singleton-proposals) · [Theorem](../ATL/Encoding/ArrivalCommonTranslation.lean#L21) · [Ordinary output](../ATL/Encoding/ArrivalCommonEndToEnd.lean#L45)

See [the follow-up](minimum-and-readout.md) for the faster ordinary readout, the precise search charges and the two representation minima. The clocks below describe the original machines.

## Result and cost convention

Start with a valid pointed explicit game on the ordinary binary input tape. Write k, p and q for its positive numbers of players, atoms and locations. Let m count the complete profiles over all locations with multiplicity, B = k + p + q + m and N be the bit length of the query-free `Bare.bits`. The [source encoding](../ATL/Encoding/ArrivalBareGame.lean) and [input budget](../ATL/Encoding/ArrivalCommonBudget.lean#L47) give B ≤ N. A tick reads the cells under the heads, changes finite control and may write one symbol and move by one cell on each tape.

[Pipeline.comparison](../ATL/Encoding/ArrivalCommonTranslation.lean#L21) gives a first halt within 1312N³ ticks. At that halt the hits tape contains the exact compact model. Read from its head towards the left. The decoder consumes the entire word, and restoring local references recovers the original arrival dictionary. The interpreted structure is reduced and valid. Its alternating bisimulation covers both carriers and relates the two start locations. The output uses at most 19N·indexWidth(N)² bits.

An optional [ordinary readout](../ATL/Encoding/ArrivalCommonOrdinary.lean) uses one additional tape. It copies in increasing positions from cell zero and returns the head to zero. For L output bits this adds one dispatch, L copies, a turn, L backward moves and one final move. The first halt is within 1379N³ ticks. [Origin](../ATL/Encoding/ArrivalCommonOutput.lean) identifies every output cell, including the surrounding blanks.

These bounds cover promised game inputs. Neither machine validates arbitrary words. The interpretation of the resulting code as a structure, including materialization of repeated memberships, is outside the clock.

## What the row control actually reads

The ordinary row begins with p label bits. Each of the k menus carries a positive unary length (ones followed by zero), then one unary destination count per proposal followed by its fixed-width indices. The width is indexWidth(q+m) on generated tables. A menu with one empty proposal has a different outer count from an empty slot.

1. [Search](../ATL/Encoding/ArrivalCommonSearch.lean) saves every consumed bit on a trail, copying the labels to the reverse buffer. It consumes the first one of each menu count and peeks at the next bit. A zero identifies the first one-action menu. Only its proposal is copied. If all menus have at least two actions, the exhausted player counter emits a single zero for the empty common list.
2. [Restore](../ATL/Encoding/ArrivalCommonRestore.lean) reinstates the player counter and moves each bit of the trail back to the input. The original suffix stays below the restored row. A separate counter restores the label count on both passes.
3. [Emit](../ATL/Encoding/ArrivalCommonSlots.lean) skips the labels, then emits one zero for each singleton slot and copies the full menu for every other player. The first count bit is delayed until the second is visible. Every destination consumes and restores the width counter, even when its bits are suppressed.
4. [Flush](../ATL/Encoding/ArrivalCommonDictionary.lean) reverses the buffered row onto the previous output. A prepared call consumes just the indicated rows. The [first-halt projection](../ATL/Encoding/ArrivalCommonPhysical.lean#L108) agrees with `RowPass.exact` for one row and with `RowPass.exact_dictionary` for the whole dictionary, preserving an arbitrary suffix and output. Repeated prepending reverses the order of the rows.

If two singleton proposals disagree, this procedure still implements `pack`. It can lose information on an arbitrary table. For games, [recover_row](../ATL/Encoding/ArrivalCommon.lean) proves that each singleton sees precisely the ordered list of numbered hits, even if different profiles have the same underlying successor.

## Accounting and composition

A [proposal](../ATL/Encoding/ArrivalCommonPayload.lean) with n destinations of width w costs 1 + (n+1) + (n(2w+3)+1) stack steps. This includes the action dispatch, the unary count, a send and reset for each index, and the end test. Each [menu](../ATL/Encoding/ArrivalCommonMenu.lean) adds the two initial transitions, the remaining unary length including its delimiter, and the final action test. The executed search prefix determines the actual rewind cost. [Scanner.linear](../ATL/Encoding/ArrivalCommonLinear.lean#L102) bounds the prepared dictionary call on D bits and r rows by 20D + 24r + 2 physical ticks. A stack instruction has two pulses. The second pulse commits any pending writes before a halt can become visible.

The [fifteen-tape writer](../ATL/Encoding/ArrivalCommonWriter.lean) reads all four unary counts and computes both index widths with the existing gauge control. The [reference pass](../ATL/Encoding/ArrivalCommonReferences.lean) consumes the start index and all q+m references. To maintain key order it calls the scanner on one row at a time, transfers each completed row to the reverse prefix and [turns the entire result once](../ATL/Encoding/ArrivalCommonOrder.lean). [Writer.transfer](../ATL/Encoding/ArrivalCommonHalt.lean) proves the exact first halt, output tape and suffix. Its [budget](../ATL/Encoding/ArrivalCommonClock.lean) uses the dictionary length only linearly. Width computation is charged against B. Substituting a cubic bound on the intermediate word into another cubic would lose the required degree.

| Stage | Ticks included |
|---|---:|
| Ordinary game input to shared arrival table on 30 work tapes | ≤ 831B³ |
| Switch to the writer, sharing the existing input stack | 1 |
| Compression on that stack and 14 extra tapes | ≤ 480B³ |
| Optional ordinary output with one more tape | 2L + 3 |

The [combined transition](../ATL/Encoding/ArrivalCommonPipeline.lean) shares the actual tape without moving the intermediate word. [Locality](../ATL/Encoding/ArrivalCommonLocality.lean) factors each tick through the finite control and scanned symbols. [Finite control](../ATL/Encoding/ArrivalCommonTable.lean#L39) exhibits a total single-valued finite transition graph, including pending commands. The proof uses finite covers. The runtime rule evaluates a transition directly.

## Where the cubic cost occurs

Let D be the length of the entire ordinary intermediate word, including its preamble. In the earlier scanner estimate only the dictionary payload is counted. Write W for the writer clock, L for the compact word length and w for indexWidth(N). For a table generated from a game, the two complete times are

- Stack output in Gate.time + 1 + W ticks.
- Ordinary output in Gate.time + 1 + W + 2L + 3 ticks.

[Writer.tight](../ATL/Encoding/ArrivalCommonReadCost.lean#L65) gives 2D ≤ W ≤ 72D. Even an immediate search hit leaves the full second pass. Its reads and the preamble supply the lower bound. For the upper bound, [width computation](../ATL/Encoding/ArrivalCommonWidthCost.lean) pays for each increment at its current length. [The dictionary payload](../ATL/Encoding/ArrivalCommonLinearWriter.lean) contains enough destination bits to absorb the remaining cost of computing both widths. The upper bound uses the arrival hypotheses.

[LinearOutput.linear_tail](../ATL/Encoding/ArrivalCommonEndToEnd.lean#L25) gives 2D ≤ W + 2L + 4 ≤ 76D. In terms of the original bits, [the intermediate length](../ATL/Encoding/ArrivalCommonIntermediate.lean) is at most 14N²w. Thus the whole stage after Gate costs at most 1064N²w. For arbitrarily large inputs the stage costs at least N²w/128. In the diagonal family k = m and the common proposal still occurs in many ordinary slots. Reading the intermediate data already has this cost. The cubic worst case of the complete schedule comes from the earlier work in Gate.

[The finite table for ordinary output](../ATL/Encoding/ArrivalCommonOutputTable.lean#L65) includes the extra scanned cell, dispatch and copy phases. [LinearOutput.comparison](../ATL/Encoding/ArrivalCommonEndToEnd.lean#L45) gives the ordinary tape contents, the first halt, the time bound, decoding and the global relation together.

## Small examples

The [clock regression](../checks/ArrivalCommonEndToEnd.lean) evaluates the exact time expressions. Each row has one state and one atom. The first has a single player with two actions. The other three have one varying player and k−1 singleton menus.

| k | m | Input N | Ordinary D | Compact L | Gate ticks | Writer W | Stack halt | Ordinary halt |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 13 | 27 | 28 | 813 | 420 | 1234 | 1293 |
| 2 | 2 | 16 | 37 | 36 | 1174 | 578 | 1753 | 1828 |
| 4 | 4 | 26 | 106 | 69 | 4466 | 1284 | 5751 | 5892 |
| 8 | 8 | 46 | 395 | 142 | 23430 | 3502 | 26933 | 27220 |

For example, the last readout adds 2·142 + 3 = 287 ticks. In the first row the empty common list adds one bit. Compact output can be longer on an individual input.

## Limits of the comparison

[Laroussinie, Markey and Oreiby, Definitions 2.1–2.3](https://arxiv.org/pdf/0804.2435#page=3) describe explicit table size and count each membership of each ATS move at each location. [Theorem 4.2(3)](https://arxiv.org/pdf/0804.2435#page=18) gives a cubic translation. Its [proof](https://arxiv.org/pdf/0804.2435#page=20) gives the more specific estimate O(q²m). Here N includes the signature, and the compact output shares both rows and common proposals. The model interpretation preserves the extensional sets. The physical construction emits a reference once per occurrence instead of repeating all referenced bits.

[Pipeline.sharp and stress](../ATL/Encoding/ArrivalCommonStress.lean) give a one-player, one-state family with N = 2m+9 and at least 2m³ ticks. It rules out a uniform O(q²m) estimate for this schedule. [Pipeline.gap](../ATL/Encoding/ArrivalCommonStress.lean#L58) shows that even the size in bits of the particular literal layout can exceed any fixed multiple of this entire compact run on the same input. Neither claim is a lower bound for all possible implementations. Retain the [two signature obstructions](arrival-wire.md#uniform-signature-obstructions) when comparing size conventions.

[Common.index_floor and output_obstruction](../ATL/Encoding/ArrivalCommonFloor.lean) isolate a second obstacle. Each original row stores at least one destination per complete profile, whether it has a singleton slot or only varying players. The word therefore needs at least m·indexWidth(q+m) bits. With k = p = q = 1 and arbitrarily many actions, even the output length exceeds every fixed multiple of q²m. This bound applies to the canonical compact encoding. It imposes no such requirement on an arbitrary bisimilar model.

## Reproduction

Run these commands from the repository root with the pinned Lean toolchain.

```sh
lake build ATL.Encoding.ArrivalCommonFloor
lake env lean checks/ArrivalCommonPhysical.lean
lake env lean checks/ArrivalCommonTranslation.lean
lake env lean checks/ArrivalCommonOrdinary.lean
lake env lean checks/ArrivalCommonEndToEnd.lean
```

[Prepared calls](../checks/ArrivalCommonPhysical.lean) include no rows, no singleton, an empty singleton, a delayed first hit, two unequal singleton proposals and a mixed dictionary. [Complete runs](../checks/ArrivalCommonTranslation.lean) inspect the shared tape before and after the switch, the last pending pulse and the exact output. The 4,096 suffix trials check the whole stack state. [Ordinary output](../checks/ArrivalCommonOrdinary.lean) exercises all words of lengths zero through eight and six composed runs.
