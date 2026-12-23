# Optional direct-generation trials

These are separate, standalone Lean diagnostics. Run each independently after building ATL.Encoding.ArrivalCommonRadixDirectory. They reuse local helper names and are not intended for import together. The three-file functional candidate ends at 597fe84f.

| File | Tested cases | Observed seconds |
|---|---|---:|
| Compare.lean | Both row machines and clock difference on 51 rows | 30.722 |
| Extended.lean | Source extraction, suffix and stack execution for all 243 ternary five-player patterns | 152.540 |
| Tape.lean | Physical output cells, head, boundary blanks and first halt for 27 row patterns | 81.722 |
| Dictionary.lean | Physical dictionary output from extracted commands on 15 two-state games | 273.205 |

Run with `lake env lean checks/extended/REP004/Dictionary.lean`, substituting each filename. The measured intervals include process startup and sampling overhead. The source extractor remains functional. The clock of the physical machine starts after extraction.
