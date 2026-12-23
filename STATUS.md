# ATL · EQ-006 · UTC

- 2026-12-23T09:43:14Z | READY | 1787 | Awaiting first run signal. Base 1ca7a6ce.
- 2026-12-23T09:45:31Z | RUNNING | 1787 | Started EQ-006 at 09:45:20 UTC. Checking main and Lean 4.33.1.
- 2026-12-23T09:46:02Z | CHECKING | 1787 | Confirmed tree 55bcc54a matches GitHub main 1ca7a6ce. Resumed clean build and queued kernel replay. Manual execution owns this run; duplicate timer disabled.
- 2026-12-23T09:46:55Z | CHECKING | 1787 | ✔ [1731/1930] Built ATL.Complexity.SATDirectionChoice (497ms)
- 2026-12-23T09:47:23Z | RUNNING | 1787 | Lean accepted states_run, body_run and right_run. Checking the exact row sequence and kernel replay.
- 2026-12-23T09:47:43Z | VERIFIED | 1787 | Block 1787 replay passed. Saved 30298531. Next: combine the two tables and prove the space bound.
- 2026-12-23T09:48:16Z | VERIFIED | 1788 | Full word transducer verified: first halt, exact output and (4+7*(3*c+2))*log2(m+2) space. Saved 52a1bf14.
- 2026-12-23T09:48:45Z | CHECKING | 1789 | Lean accepted Writers, PHard and the shared reduction for both modes. Checking necessity of K > 0.
- 2026-12-23T09:49:19Z | VERIFIED | 1789 | hard_iff and simultaneous passed kernel replay, including cap 0 and shared-map checks. Saved 609854f2. Started full audit.
- 2026-12-23T09:50:01Z | CHECKING | 1790 | 1,933 jobs passed. Checking legal one-player outputs and true negative answers separately from parse failures.
- 2026-12-23T09:50:52Z | CHECKING | 1790 | Baseline clean build complete. 8,075 queries and 55,586 roots checked. Corrected negation rewrite. Legal output and both polarities elaborate.
- 2026-12-23T09:51:06Z | VERIFIED | 1790 | Legal output, uncapped hardness and explicit negative hardness replayed. Saved 3d15c1bf.
- 2026-12-23T09:52:06Z | RUNNING | 1791 | Clean build passed. Kernel replay and full Audit.lean running. Starting a finite two-pass compiler for the InP bridge; unrestricted Driver is insufficient.
- 2026-12-23T09:52:51Z | CHECKING | 1791 | DoubleSweep finite control, column alphabet, machine decoding and growth law elaborated. Preparing exact TickPath proof.
- 2026-12-23T09:54:00Z | CHECKING | 1791 | Exact sweep path: generalized the input proof to non-injective encodings. Fixed stored-view unfolding. Checking the compiled module.
- 2026-12-23T09:54:15Z | VERIFIED | 1791 | DoubleSweep.initial and stored take exactly 2*(width+1) live ticks including the empty input. Saved 64d49e9d.
- 2026-12-23T09:55:18Z | VERIFIED | 1792 | DoubleSweep.first_halt costs d*(2*m+d+1). The membership transfer and 15 direct machine checks passed. Saved 9b74b7a7.
- 2026-12-23T09:55:56Z | CHECKING | 1792 | 3,069 direct machine runs passed for every binary word of lengths 0 to 9, three start states. Extending to length 12.
