# Unattended ATL proof sessions

Use one writer in this repository. Read [ESTADO.md](ESTADO.md), [AGENTS.md](AGENTS.md) and [recent runs](sessions/README.md). Work within the requested duration. Keep the latest remote source revision, acceptance criterion and first unfinished lemma visible throughout the run.

## Start and take ownership

1. Record the observed UTC start of setup. Read the actual remote main SHA and its tree, recent commits and the previous run record. Check any predecessor task and local edits. A scheduled time, task status or previous narrative alone cannot establish what ran.
2. Use an isolated, clean checkout of that revision. Preserve any dirty or divergent checkout. Use the pinned Lean and Lake versions. Reuse trusted local build products from the same toolchain in a private copy and let Lake validate them. Never share a writable build directory with a second worker.
3. Run the commands below from the repository root on Linux with Python 3.10+ and Git. Set BASE from an independent remote read. An older local HEAD is insufficient. Choose one acceptance criterion from the current handoff.

```bash
python3 scripts/session.py status
python3 scripts/session.py start "REP-004 | prove the first physical row-scan invariant" --base "$BASE"
git add sessions
git commit -m "Open ATL proof session"
git push origin HEAD:main
```

4. Read main back and confirm that the published commit, tree and current session ID are yours before editing. The push must descend directly from the observed tip. If another writer wins, discard no work. Inspect the new tip and wait or do read-only analysis. Never force-push, automatically merge session records or retry an old opening against a newer tip. The scripts do not contact GitHub. The worker publishes and verifies each update.

## Recovery

- An open record blocks another start. A gap over 20 minutes triggers inspection. A long build can explain a gap. Check actual processes where available, task history, new commits and any recovery branch. Wait for a live predecessor. Never infer termination solely from elapsed time.
- Once termination is confirmed, preserve unverified changes separately. In a clean current checkout run `python3 scripts/session.py recover "Last safe revision and reason" --previous "$ID"`. Publish and read back the interrupted record, refresh BASE, then start. Recheck the first missing obligation. If the previous task reported failure but committed work, recover the actual work.
- If the remote is unavailable, retain a local commit and the log. Reconcile with the remote before a later publication. Report any local-only result and the exact missing step. Avoid a second writer while ownership is uncertain.

## Work and measure

Publish a concise technical event at approximately 15, 30 and 45 minutes for a one-hour run, at a completed lemma or before a long check. Use real UTC readings. Never wait to fill a slot or manufacture progress. Small adjustments for active checks are expected. If a proof stalls, record the failed approach, the smallest remaining claim and a revised strategy on that claim. Continue on its prerequisites before changing topics.

Keep experimental edits outside the clean recording checkout if needed. Commit safe inputs locally first. Include the goal, the exact lemma or failure and next step in the event. Use a recovery branch for unfinished code. Leave main buildable. Include a reference to the branch and commit in the record. Publish the session files together after each checkpoint using the same single-writer rules. Do not publish private task text or raw console logs.

```bash
python3 scripts/session.py mark "Scan invariant | boundary case still open | next prove suffix preservation"
python3 scripts/session.py focus "Row pass" --module ATL.Encoding.ArrivalCommonPass
```

Replace the example module with the actual changed target. Run relevant diagnostics under checks/ separately and record their exact results. Prefer new downstream modules when that preserves natural mathematical boundaries. Even a small edit to a central import can trigger a large rebuild. Reuse focused builds while iterating. Avoid repeating a full check for every intermediate lemma.

For an early dependency check after updating the public imports and Audit.lean, run
`python3 scripts/session.py queries "Public axioms" --timeout 300`. This builds the default targets first and checks the exact multiset of named axiom queries. It skips examples and other regression commands in Audit.lean. A successful query run cannot authorize full closure. Use it when useful during development, avoiding duplication immediately before the full suite. To close a partial run, repeat focus on the intended module immediately before checkpoint.

## Close or hand off

Plan the verification window from observed durations, including a margin for publication. The last five minutes may be insufficient. Use one of these outcomes.

| Outcome | Command and meaning |
|---|---|
| Full checks | Run `python3 scripts/session.py verify "Candidate scope" --timeout 1800` with the actual remaining verification budget in seconds. On success run `python3 scripts/session.py finish "Next exact obligation"`. |
| Focused only | Following a successful focus on the intended module, run `python3 scripts/session.py checkpoint "Module checked. Next run full verification."`. This replays that module. Keep outstanding checks explicit. |
| Blocked | Run `python3 scripts/session.py blocked "Failure, last safe revision and next action"` on failed checks, timeouts or unresolved work. Preserve the actual failure even if a narrower check passes. |

The full sequence builds the default targets, runs checks/KernelDependencies.lean, compares each Audit.lean axiom request including duplicates with its result, and replays ATL with leanchecker. Each stage records its command, monotonic duration, exit code and output digest. Exit 124 indicates a timeout. Logs stay under the Git directory in atl-session. The source fingerprint covers tracked Lean files, the toolchain, Lake configuration and session verifier. Rerun after changing these inputs. Never promote a focused result to full status. Import intended public modules, extend the audit, check changed diagnostics and inspect the statement against the original claim. Passing commands alone cannot establish scientific coverage.

Refresh the scientific handoff under the existing ESTADO.md rules. Commit the final record and appropriate changes, check the diff, publish and read back the remote commit and tree. Run status from a matching checkout. Cite the published commit in the private report. Git history identifies the final revision without a self-referential commit ID.

Report in Spanish unless requested otherwise. Include setup start, first and last observed events, elapsed wall time, measured check durations, unexplained gaps, actual proofs, missing checks, blockers, remote revision and the next obligation. Separate scheduler timestamps from worker timestamps. Time between events includes waits and cannot measure continuous reasoning. A monitor update requires a successful publication. An interrupted process cannot send its own final report.

## Connector fallback

If Git transport fails, keep certificate verification enabled. Use the authorized GitHub connector to read the main commit, its tree and the complete recursive tree response. Save that JSON and the trusted script outside a new empty Git repository. The following command runs inside the new repository.

```bash
python3 "$TOOLS/snapshot.py" "$MANIFEST" --tree "$TREE" --cache "$LOCAL_REPO" --blobs "$BLOBS"
```

Exit 2 lists missing object IDs and paths. Supply exact blob bytes named by ID outside the checkout, then rerun. The script checks the complete tree before checkout. Commit the staged snapshot locally and start with both `--base "$BASE"` and `--tree "$TREE"`. The snapshot has local history. For publication use the connector to create a tree based on the observed remote tree, compare it with the local tree, create a commit parented by the observed remote SHA and advance main without force. Verify the resulting SHA and tree. Do not push synthetic local history.

## Reproduce the operational tests

```bash
python3 scripts/test_session.py -v
bash scripts/test_session_integration.sh
```

The first suite simulates failures. The second runs the pinned Lean on a small project, races two writers against a disposable local remote and checks the published result from a fresh clone. Both leave the working branch untouched.
