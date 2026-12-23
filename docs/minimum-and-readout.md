# Minimum word lengths and physical readout

23 December 2026 · REP-004 · Blocks 1847–1855

[Original machine](physical-compaction.md) · [Verification](../PROGRESS.md#minimum-words-and-first-halts) · [Source convention](arrival-wire.md#comparison-with-lmo08)

## What is minimized

Let N denote the input length, q the number of game states, k the players and m the joint profiles summed over rows. The arrival construction keeps the q starts and m distinct hits. D counts bits in the ordinary dictionary on the intermediate stack. L counts bits in the final dictionary with a local field for shared singleton proposals. Both include headers, labels and the reference directory.

[Minimum.rekey](../ATL/Encoding/ArrivalCommonOptimal.lean) handles equality after expansion. Two different starts cannot select the same key. Indeed, each proposal contains a hit and the hit identifies its source. Inject the starts into the candidate keys and charge each chosen row once. Unused keys and increasing index widths can only increase the cost.

[Minimum.Agrees](../ATL/Encoding/ArrivalCommonNormalized.lean) compares normalized menus of the actual numbered sources. Map the source destinations through an injection, normalize again in the new numbering and compare the two lists of distinct supports up to permutation. For example, reversing names on three states takes the support [0,2] to [2,0]. Its normalized image is [0,2]. Comparing sorted lists immediately after mapping would incorrectly reject this case.

The forward inclusion gives a distinct target proposal for every action since different actions have disjoint nonempty cells. The reverse inclusion excludes spurious destinations from the union. Together they are equivalent to the two matching fields of [Match](../ATL/Encoding/ArrivalCommonExtensional.lean). State and player injections may leave unused names. The target must have at least the source atom count. Menu order, repeated destinations and repeated proposals are immaterial. The test only looks at renamed starts. It alone does not establish label preservation, validity or bisimulation.

[renamed_minimum](../ATL/Encoding/ArrivalCommonRenamed.lean) and [plain_minimum](../ATL/Encoding/ArrivalCommonPlainMinimum.lean) give the two minima in their respective formats, even with an arbitrary suffix. To charge the plain dictionary, [literal](../ATL/Encoding/ArrivalCommonInline.lean) keeps every menu inline. Each player separately pays for all hits. The canonical outputs attain their bounds.

## What the intermediate stack costs

Write r for the number of local references, S for stored compact memberships, and B for one plus the destination index width. [Savings.balance](../ATL/Encoding/ArrivalCommonSavings.lean) proves

    D + q + S B = L + 2r + km B.

Each new common field adds a terminator. Each singleton omitted from an inline slot saves two delimiters. Every removed membership saves B bits. A compact word can therefore grow when there are no singleton menus.

[Savings.upper and diagonal_ratio](../ATL/Encoding/ArrivalCommonRatio.lean) give D ≤ (k+2)L for every game and kL ≤ 20D on an unbounded family. [The time after Gate](../ATL/Encoding/ArrivalCommonStageRatio.lean) lies between 2D and 76D. No uniform multiple of the final readout time bounds this stage. In particular its worst ratio to the minimum final length grows linearly with k.

A stack of D positive-position bits starting from a blank tape requires at least D+1 transitions to reach and write cell D. The [matching command sequence](../ATL/Encoding/ArrivalCommonStackFloor.lean) assumes the word is already known. [Gate](../ATL/Encoding/ArrivalCommonGateFloor.lean) satisfies the same local-motion constraint throughout the load and both microsteps of the engine. [Savings.materialization](../ATL/Encoding/ArrivalCommonMaterialization.lean) applies even to another plain writer with renamed menus. It leaves open a direct writer that skips this intermediate representation.

## Ordinary output and online reading

For a destination starting blank at zero, [Travel](../ATL/Encoding/ArrivalCommonTravel.lean) allows any sequence of single-cell commands. The final head must be at zero again. The exact geometric minimum is zero for an empty answer, one for a single bit and 2L−2 for L ≥ 2. [Attainment](../ATL/Encoding/ArrivalCommonExcursion.lean) uses prior knowledge of the last cell. The old copier takes 2L+2 ticks.

[Marker](../ATL/Encoding/ArrivalCommonMarker.lean) reads a stack without advance length information. It delays writing by one bit, leaves position one blank and retains that bit in finite control. When the source becomes blank, it writes the pending last bit while turning left. On the way back it fills the hole and moves directly into the halting state at cell zero. Lengths zero, one and two have explicit exits. [First halt](../ATL/Encoding/ArrivalCommonMarkerHalt.lean) occurs at max(L+1, 2L−1). All compact tables have at least two bits.

[Online.penalty](../ATL/Encoding/ArrivalCommonCausal.lean) assumes that the destination configuration and the halt observation up to time n depend only on the first n bits when n bits are available. At an earlier halt on a word of length L, the head at time L must already be too far left to match the marker time on any strict extension. [Marker.optimal](../ATL/Encoding/ArrivalCommonOnline.lean) therefore rules out a reader that is everywhere as fast and somewhere faster on **all binary words**. The hypothesis excludes length advice. This comparison need not hold on a restricted prefix-free language.

[Finite control](../ATL/Encoding/ArrivalCommonMarkerTable.lean) and [composition](../ATL/Encoding/ArrivalCommonMarkerPipeline.lean) retain the 45 tapes and the original global alternating bisimulation. The new first halt is exactly three ticks earlier on every game. Its time T satisfies

    3D + 2L + 2 ≤ T ≤ Gate.time + 76(k+2)L,
    T + 3 ≤ 1379 N³.

| Input | N | D | L | Writer ticks | Previous T | Marker T |
|---|---:|---:|---:|---:|---:|---:|
| Pipeline.single 1 | 13 | 27 | 28 | 420 | 1,293 | 1,290 |
| Full.exampleGame 1 | 16 | 37 | 36 | 578 | 1,828 | 1,825 |
| Full.exampleGame 3 | 26 | 106 | 69 | 1,284 | 5,892 | 5,889 |
| Full.exampleGame 7 | 46 | 395 | 142 | 3,502 | 27,220 | 27,217 |

## Exact row charges

[Scanner.projected and Writer.ledger_halt](../ATL/Encoding/ArrivalCommonLedger.lean) replace simulation clocks by counts. Let I and O be the ordinary and compact row lengths. Let P count the labels and menus through the first singleton, or all bits if none exists. Let V and j count memberships and menus in the visited menus, M all memberships, and δ one on failure and zero otherwise. Define

    E = 3P + 2V + 2j + δ + 2M + 2k.

The prepared row reaches first halt in 4I + 2O + 2E + 22 ticks and projects to RowPass.run with the same suffix and old output. The writer also reverses every compact row and the complete buffer. Its exact physical cost is twice setup, plus the sum of 4I + 4O + 2E + 28 over rows, plus 2L + 4.

[Order.difference](../ATL/Encoding/ArrivalCommonOrderHalt.lean) compares two actual input orders. If a singleton is first in one order, every player preceding the first singleton in the other adds exactly twice [visitCharge](../ATL/Encoding/ArrivalCommonFirstSlot.lean). Both lengths agree. This result compares prepared inputs. A compiler choosing to reorder players must also implement the renaming and account for its cost.

## Boundary of the result

[LMO08, Definition 2.3 and Theorem 4.2](https://arxiv.org/pdf/0804.2435#page=18) count extensional memberships and ask for an alternating-bisimilar model. The two bit minima concern the arrival menus in specified binary layouts. Neither binds all bisimilar targets. Even the one-bit transducer obstruction to a uniform q²m budget uses the stated representation hypotheses. REP-004 stays partial.

## Reproduction

Run from the root with the pinned toolchain.

```bash
lake build
for name in Minimum Support Normalized Marker Savings Order
do
  lake env lean "checks/ArrivalCommon${name}.lean" || exit 1
done
lake env lean checks/KernelDependencies.lean
lake env lean Audit.lean
lake env leanchecker -v ATL
```

[Marker trials](../checks/ArrivalCommonMarker.lean) cover all words through twelve bits and eight full translations. [Savings trials](../checks/ArrivalCommonSavings.lean) check 25 games and the four clocks above. [Order trials](../checks/ArrivalCommonOrder.lean) check both directions of the player order, the no-singleton case and a singleton with an empty proposal. For the extended stress tests increase the integrated range in Marker from four to six and the family range in Order from four to six. The larger tests are substantially slower.
