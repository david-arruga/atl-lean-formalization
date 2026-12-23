# ATL session monitor

All timestamps are UTC. Elapsed time includes waits.

See the [protocol](../SESSION_PROTOCOL.md) and [scientific handoff](../ESTADO.md).

| Last event | State | Minutes | Longest gap (min) | Goal | Evidence |
|---|---|---:|---:|---|---|
| 2026-12-23T23:02:27+00:00 | open | 1.0 | 0.5 | REP004-P3-1856 / REP-004 / verify restricted generation and derive contiguous destination blocks from Direct.base to Restricted.cell | [record](20261223T230127-c058119d.json) |
| 2026-12-23T21:52:29+00:00 | checks-passed | 59.9 | 15.6 | REP-004 / review and verify the minimum compact length under renamed start menus, then lift the bound to physical readout | [record](20261223T205233-4caedbd1.json) |
| 2026-12-23T20:50:41+00:00 | checks-passed | 60.0 | 9.2 | REP-004 / implement the finite singleton search and prove exact head restoration and ticks on ordinary rows | [record](20261223T195043-25675dd0.json) |

## Latest session

| UTC | Elapsed (min) | Event |
|---|---:|---|
| 2026-12-23T23:01:27+00:00 | 0.0 | Started |
| 2026-12-23T23:01:56+00:00 | 0.5 | Recovered only six files. Check restricted order, writes and final profile count passed |
| 2026-12-23T23:02:15+00:00 | 0.8 | Build before axiom queries |
| 2026-12-23T23:02:18+00:00 | 0.8 | Six-file recovery before contiguous blocks passed (queries only) |
| 2026-12-23T23:02:27+00:00 | 1.0 | 1856 / Only the six e3798784 files recovered. The head loop preserves tail order. Suffix and final address counts checked on 26 games. Initial diagnostic replay path mismatch resolved in the private Lake tree. All four targeted replays passed in 3.015 s. Next factor ranks into contiguous blocks. |
