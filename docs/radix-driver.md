# Physical generation of the radix command stream

24 December 2026 · Phase 1 · REP-004 · Block 1858

## Why another control is needed

[Source.extract](../ATL/Encoding/ArrivalCommonRadixDirectory.lean) reads a promised bare game with a suffix. Its list operations and delayed domain argument do not give a tape clock. [Labels.physical](../ATL/Encoding/ArrivalCommonRadixLabels.lean) takes the inline stream as a continuation. A separate first halt for the inline stream would still leave the input heads, saved labels and counters unaccounted for. This work concerns the preparation of [direct generation](direct-generation.md) in the forward direction of REP-004.

The existing [physical compaction](physical-compaction.md) and [signature separations](arrival-wire.md#uniform-signature-obstructions) remain in force. [LMO08, Definitions 2.1–2.3](https://arxiv.org/pdf/0804.2435#page=3) measure explicit games by locations and table size. For an ATS they count locations and memberships of the available sets at each location. The singleton intersection requirement is semantic. Sharing a proposal or a directory row preserves its meaning but changes the stored length. [Theorem 4.2(3–4)](https://arxiv.org/pdf/0804.2435#page=18) asks for a cubic forward and exponential reverse translation up to alternating bisimulation. The forward proof gives a finer estimate on page 20. The following clocks count simultaneous stack transitions. Multiply by two for the physical pulses. Neither a bit bound on a different writer nor an exact clock for this schedule settles the structural comparison. A varying player or proposition signature must still be charged or explicitly bounded.

## The row

The seven files recovered from [bc6e786f](https://github.com/david-arruga/atl-lean-formalization/commit/bc6e786f1dc6ce5d3c184d9bd1ca283c44a22c14) comprise five controls and two checks. [Repeat.once](../ATL/Encoding/ArrivalCommonRadixActions.lean) decrements the remaining action count and uses the remainder as an index. It restores the configuration and the source. The output is a stack, so descending calls prepend instructions in ascending order. [Arity.complete](../ATL/Encoding/ArrivalCommonRadixArity.lean) borrows and restores the position prefix. [Inline.complete](../ATL/Encoding/ArrivalCommonRadixInline.lean) emits only the empty marker for a singleton. Otherwise it measures again after the action loop to prepend the arity literal. [MenusRun.sweep](../ATL/Encoding/ArrivalCommonRadixMenus.lean) applies the same order argument to players. The boundary between earlier and later counts shifts after every player except zero.

[PrefixRun](../ATL/Encoding/ArrivalCommonRadixProgram.lean) reads the labels once. It stores them in reverse under a zero delimiter below the saved action count. [Protect.safe](../ATL/Encoding/ArrivalCommonRadixProtect.lean) checks that the nested instructions only push true or pop a live mark on this stack. The simulated empty observation hides the delimiter. This remains true when a saved label is itself false. The last player's setup starts with k−1 earlier and zero later players. At the end, zero earlier and k−1 later players reconstruct k. [Packing](../ATL/Encoding/ArrivalCommonRadixPacking.lean) consumes the whole returned record and reenters Labels just after the read phase. Shared output and labels precede the inline lists on the same tape.

For k positive, base B and address width W, PrefixRun.ledger gives the sum of Labels.steps, MenusRun.cost plus its final step, and **2(k+B+W)+7**. The first halt leaves all menu headers, the table and any following word on the input. The output includes an arbitrary continuation. This is a conditional interface with unary parameters.

## The directory

[Advance](../ATL/Encoding/ArrivalCommonRadixAdvance.lean) projects the menu product and destination loop of Census. Once rewind begins, control cannot return to the next-row test. This excludes an earlier exit and licenses dropping history writes on the forward segment. The live rule neither loads a table length nor examines a target as a header. With E profiles and source width D, [the scan](../ATL/Encoding/ArrivalCommonRadixSkip.lean) pays Feed.menuTime from product one, k+2 steps to restore and enter the destination loop, and E(2D+3)+1 steps to cross the table. The base increases by E even when every destination repeats.

[Driver](../ATL/Encoding/ArrivalCommonRadixDriver.lean) stores the reversed accumulated commands below six unary fields on the player stack. [Archive.safe](../ATL/Encoding/ArrivalCommonRadixArchive.lean) protects that stack across the full row call, independently of the label delimiter. [Store](../ATL/Encoding/ArrivalCommonRadixStore.lean) and [Transfer](../ATL/Encoding/ArrivalCommonRadixTransfer.lean) charge every mark. The four live parameters are copied and restored. The source width and remaining row count are moved. The output of each call transfers to the accumulator, then the table scan supplies the next base. [Driver.batch](../ATL/Encoding/ArrivalCommonRadixBatch.lean) uses Source.at_head at the current cut. One reversal at the end yields the original state order. [Driver.extracted](../ATL/Encoding/ArrivalCommonRadixDirectoryRun.lean) still assumes the signature and both widths.

## The bare game and the dictionary

[Extract.physical](../ATL/Encoding/ArrivalCommonRadixExtract.lean) starts at the first signature bit with every other stack empty. It computes the exact pair specified by Source.extract on any word of the form Bare.bits g ++ u. The word u can be empty, look like another field or contain a whole second game. The controller does not need its length. [Pilot](../ATL/Encoding/ArrivalPilotPoint.lean) consumes the positive unary headers and the fixed-width start. [Cleanup](../ATL/Encoding/ArrivalCommonRadixClean.lean) discards the saved point, copied pair and duplicate counters. [Census](../ATL/Encoding/ArrivalCensusHalt.lean) restores the original directory after computing the number of copies. [Gauge](../ATL/Encoding/ArrivalGaugeHalt.lean) derives the target width. The restored state count seeds both the initial base and the number of rows. A fixed permutation connects the resulting registers to Driver. No caller supplies a factor, count, base, width or split of the word.

[Join.physical](../ATL/Encoding/ArrivalCommonRadixHandoff.lean) composes this run with RadixRow on the **same fifteen binary stacks**. Write U for the number of arrival copies, D for the source state width, W for the target width, k for players and p for atoms. The measured handoff drains p, k, U, W and D. One step enters cleanup and each drain includes its exit. The handoff therefore costs p+k+U+W+D+6. It changes the assignment of tapes by a fixed involution. No instruction copies the command stream in one step. The suffix is hidden under a separate delimiter in the width register during emission. [The safety proof](../ATL/Encoding/ArrivalCommonRadixGuard.lean) covers the product calls, conversions and stride loop. The last transition removes the delimiter. The entire physical clock is

$$2\bigl(\mathrm{Extract.steps}+\mathrm{Join.handoff}+\mathrm{RadixRow.steps}+1\bigr).$$

The result has the compact dictionary on out, the original suffix on right, and every other stack blank. [Join.readback](../ATL/Encoding/ArrivalCommonRadixReadback.lean) identifies the observed words by tape injectivity. Prepending Writer.preamble (Bare.table g) recovers the canonical compact encoding, and the decoder then returns the compact table and the same suffix. That equation does **not** compute the preamble. In particular the original starting point and the destination values are discarded after their widths have been respected. Equal sizes and labels can therefore yield the same dictionary and different references. A complete translation must retain or recover those fields.

## Reproduction and distinguishing inputs

After lake build, run lake env lean on each path below. The sets overlap. Do not add them up as independent games.

| Path under checks/ | Cases | Property |
|---|---:|---|
| ArrivalCommonRadixActions.lean | 30 | Exact action sequence with a saved configuration |
| ArrivalCommonRadixInline.lean | 8 | Independent label and menu calls with a functional handoff |
| ArrivalCommonRadixProgram.lean | 30 games, 60 rows | Joined row at both endpoints, all ternary triples and one-player arities |
| ArrivalCommonRadixDirectoryRun.lean | 30 | Whole directory, bases, first halt and remaining tape |
| ArrivalCommonRadixExtract.lean | 10 | Bare input against Source.extract, one to three states |
| ArrivalCommonRadixHandoff.lean | 9 | Dictionary and suffix cells, final scratch, last live pulse, first stop |

The last check includes an internal starting state and action-dependent destinations. In that case the input has 49 bits, the command stream 545 and the dictionary 90. Extraction takes 3,555 stack steps, handoff 26, emission 2,490 and return one. This gives 12,144 physical pulses. The figures come from evaluating the clocks and comparing the last live and first stopped phases. They are not elapsed seconds or a general complexity estimate.

## Remaining interface

The preamble comprises four positive fields, the widened starting index and all fixed-width references. [Writer.prepare](../ATL/Encoding/ArrivalCommonReferences.lean) consumes an already materialized preamble. Using it as the construction would assume the missing result. The next comparison must account for how the start and every table target reach those fields and how they survive emission. Promised input, validation, compact output, extensional materialization and the signature assumptions remain separate.

### A distinguishing case for the next controller

Take one player, one atom, two locations, one move everywhere and labels false then true. The two starting copies occupy indices 0 and 1. The two hits therefore have addresses 2 and 3. Each row emits its label, a singleton list containing its two-bit hit address and an empty inline slot. Reading the fields by hand gives the dictionary `010100110110` in all eight choices of starting location and ordered pair of destinations. The following three cases are enough to exercise the two independent omissions.

| Start | Destinations in row order | Bare input | Required preamble |
|---:|---|---|---|
| 0 | 0, 1 | `1010110001001101` | `101011110110000101` |
| 0 | 1, 1 | `1010110001011101` | `101011110110000111` |
| 1 | 0, 1 | `1010110101001101` | `101011110110010101` |

The source start takes one bit and its widened copy takes two. The reference array begins with the identity fields 0 and 1 followed by the two original one-bit destinations. This is a field-level calculation, checked by enumerating the eight combinations separately from Lean. Use it as a regression specification. The 12 dictionary bits alone cannot distinguish the two pointed games with start zero. Their unique next steps from zero disagree on the atom.

### Reuse boundary for block 1859

Let x be Bare.attach g. The first target equation is

```lean
Writer.preamble (Bare.table g) =
  Preamble.output x ++ (Slices.parts x).flatMap Slices.Part.dest
```

[Front.factor](../ATL/Encoding/ArrivalCommonRadixPreamble.lean) now proves this equation in [block 1859](rep004-correspondence.md). [Slices.copied](../ATL/Encoding/ArrivalReferenceBits.lean) handles profile order and the full reference vector. [Slices.assemble_eq](../ATL/Encoding/ArrivalAssemble.lean) shows how to transport the state count and its dependent start together. [Preamble.execution](../ATL/Encoding/ArrivalPreambleBound.lean) writes the identities, and [Bare.setup](../ATL/Encoding/ArrivalBarePilot.lean) reaches that prefix with the directory intact. The following Feed pass also constructs ordinary proposals. Reusing the whole pass would lose the direct construction. [Capture](../ATL/Encoding/ArrivalCommonRadixCaptureRun.lean) retains the successful target reads on a separate stack while maintaining the full rewind history. [Compiler.physical](../ATL/Encoding/ArrivalCommonRadixCompilerPhysical.lean) supplies the finite controller and exact halt.
