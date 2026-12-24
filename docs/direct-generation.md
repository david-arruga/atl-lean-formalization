# Direct proposal generation from menu sizes

23 December 2026 · REP-004 · Block 1856 · [Verification](../PROGRESS.md#direct-proposal-generation)

## What is generated

Fix a state, player and legal action. Let $B$ be the row offset `Direct.base`, $n$ the product of earlier menu sizes, $d$ the selected arity, $i$ the zero-based action and $w$ the product of later menu sizes. Empty products equal one. [Blocks.factor](../ATL/Encoding/ArrivalCommonBlocks.lean) gives exactly $n d w$ joint moves. The selected destinations are the concatenation, in increasing order of $p$ from zero through $n-1$, of the intervals

$$[B + iw + pdw,\ B + iw + pdw + w).$$

For menus of sizes 2, 3 and 2, selecting action 1 of the middle player at base 7 gives 9, 10, 15, 16. The first player has one block. The last has unit blocks. A singleton gives one contiguous range after concatenation. No discarded profile is built or tested by this enumeration.

[Restricted.order](../ATL/Encoding/ArrivalCommonRestricted.lean) proves equality as lists. At coordinate zero the selected head occurs exactly once. At a successor coordinate, filtering distributes over the outer concatenation and pulls through each join. The induction hypothesis thus applies inside each unchanged head group. [Blocks.ranks](../ATL/Encoding/ArrivalCommonBlocks.lean) groups the natural prefix indices in exactly that order. The proof of the bound on identifiers allows [Blocks.emit_eq](../ATL/Encoding/ArrivalCommonBlocks.lean) to recover the typed list, including multiplicities.

[Restricted.write_eq](../ATL/Encoding/ArrivalCommonRestrictedWriter.lean) preserves an arbitrary trailing word. It builds the shared list once when a singleton exists and visits only nonsingleton inline menus. [Restricted.exact_total](../ATL/Encoding/ArrivalCommonRestrictedCost.lean) counts complete profiles sent to the address function in this functional writer. Partial tuples, reference construction, arithmetic and tape travel are outside that count. The interval machine below uses no profile objects.

## Two physical inputs

Both drivers use fifteen simultaneous tapes with a fixed finite control and two physical pulses per stack step. Both return the exact list or row field with an explicit first-halt equivalence. The clock includes tests on empty stacks.

1. [Stream.row_halt](../ATL/Encoding/ArrivalCommonStrideRow.lean) accepts a stream of literals and prepared cells. Each cell has two unary counts and two fixed-width fields for start $x=B+iw$ and gap $y=(d-1)w$. [Stream.row_bound](../ATL/Encoding/ArrivalCommonStrideBound.lean) bounds the whole run by $46L+4$ physical ticks for a compact row of $L$ bits. This includes loading and clearing the fields.
2. [RadixRow.row_halt](../ATL/Encoding/ArrivalCommonRadixRow.lean) accepts literals and framed unary factors. Each request supplies the prefix factors once, the suffix factors three times, the action index, the predecessor arity, the row base and the register width. The loader makes the two zero pads. [Setup.products](../ATL/Encoding/ArrivalCommonStrideOperands.lean) computes $n,w,x,y$ and [Setup.prepared](../ATL/Encoding/ArrivalCommonStrideConvert.lean) converts the last two to binary and clears their unary copies. [Setup.fits](../ATL/Encoding/ArrivalCommonStrideRadices.lean) uses the last legal action to bound the gap, even if the request selects another action.

Labels and outer framing use literals. Destination fields come from the counters. The row compiler chooses the first singleton, provides the operand frames and determines which menus are inline. Neither driver yet consumes the original game word. No change to the original-input cubic theorem or the representation conventions follows.

## Cost and transfer

With $b$ address bits the isolated [register machine](../ATL/Encoding/ArrivalCommonStrideHalt.lean) uses exactly

$$b+4+nw(3b+5)+n(2b+5)$$

stack steps. It copies each old value and adds one with a full-width carry pass. A silent addition of the gap advances to the next start. A final unused jump is charged. Overflow can affect unused register values. All copied values fit. One unary mark per emission supplies the list header. The counter passes, rewinds, header and reversal are included in [Stride.ledger](../ATL/Encoding/ArrivalCommonStrideBudget.lean).

[Setup.exact_setup](../ATL/Encoding/ArrivalCommonStrideEstimate.lean) adds the four product calls and handoffs plus $(x+y)(2b+5)+7$ stack steps. The product cost includes the full input even for action zero. A zero multiplier can eliminate output while leaving later factors to be read.

Let $T_r,T_p$ denote physical first halts, $I_r,I_p$ the two command lengths and $S$ the sum of setup steps across all actual cells. [RadixRow.row_difference](../ATL/Encoding/ArrivalCommonRadixLedger.lean) proves

$$T_r + 2I_p = T_p + 2I_r + 2S.$$

The common header generation, collection and reversal costs cancel. The prepared bound therefore cannot be applied to the radix machine without accounting for input length and setup.

## Next interface

The [physical driver](radix-driver.md) and [direct compiler](rep004-correspondence.md) now discharge the command and preamble obligations described below.

Construct the radix command stream from a framed source row, without listing the ordinary proposals. First prove an exact suffix-preserving decomposition of the source menu headers into earlier, current and later radices. Then charge the physical selection, replication and base updates. Maintain the separate directory and reference obligations when connecting the result to the original input.

An [isolated implementation](https://github.com/david-arruga/atl-lean-formalization/commit/597fe84ff6f3e0446ee42e9a3677935fdf053887) now covers the functional part of this interface. The 1856 verification excluded that follow-up. [Block 1857](radix-extraction.md) integrates its three files and adds physical request preparation.

## Verification environment

[Checked snapshot](https://github.com/david-arruga/atl-lean-formalization/commit/f69212224b11a124c106cbf43f2af84411ddfb83) · [Integrated sources and four stage digests](https://github.com/david-arruga/atl-lean-formalization/commit/d595ce1bde8ff4f4adfdbfdcf4587c2bab129207) · [Monitor](../sessions/20261223T230127-c058119d.json)

The pinned distribution included Lean 4.33.1 and Lake 5.0.0. The private cache came from the same toolchain. Focused passes used LEAN_NUM_THREADS=2. The single global run used LEAN_NUM_THREADS=3, nine visible CPUs, no competing proof run and no swap. This is a worker setting. Total OS thread counts include runtime support. LeanChecker accepts verbose mode and a single-module fresh mode in this release. The standard global command was unchanged.

| Stage | Seconds | Sampled peak process RSS in KiB | Maximum observed process threads |
|---|---:|---:|---:|
| Lake build | 0.567 | 138,992 | 8 |
| Kernel dependencies | 68.010 | 2,309,452 | 7 |
| Audit | 455.980 | 1,269,168 | 12 |
| Kernel replay | 412.463 | 2,944,136 | 6 |

The parent process measured 2,943,884 KiB maximum child RSS via getrusage. The separate process samples above were taken roughly every half second. Minimum sampled available memory was 6,529,804 KiB. No cgroup memory limit or event counters were exposed. Peak sampled replay CPU consumption was about three cores. No exit 137 occurred in this run. These observations cannot establish the cause of the earlier interruptions.

All four input fingerprints were `cd74aa4fd3f6f64994bcb8acd8947df9c26916d4f2d32e435cb0cbcaf58d431e`. A separate comparison checked exact equality between the source module names and the replayed names, and all four logs matched their recorded digests. Source modules include the import root. The six diagnostic modules were replayed separately.

## Timing and recovery

Setup began at 22:59:26 UTC on 23 December. Remote readback confirmed ownership at 23:01:38 UTC, eleven seconds after the local opening record. The full run occupied 937.526 seconds including instrumentation. Sixty-five timed command groups occupied 1,822.063 seconds in total, including the full run, isolated follow-up and retries. This excludes short interactive elaboration probes. Time awaiting results overlaps command durations. Event gaps include these waits and do not measure continuous reasoning.

The auxiliary source query file initially used an unsupported display option. Removing that option gave exit zero with all fourteen isolated reports and only permitted dependencies. This temporary file was outside both source trees. The [optional extended diagnostics](https://github.com/david-arruga/atl-lean-formalization/tree/19dbc92af91140f2ee23bce19a5c66d9d2a5b0f8/checks/extended/REP004) are separate from the three-file recovery delta ending at 597fe84f.
