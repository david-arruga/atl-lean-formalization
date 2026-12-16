# Menu preparation and reuse

[Proof catalogue](../THEOREM_CATALOGUE.md#menu-preparation-and-reuse) · [Verification](../PROGRESS.md#menu-preparation-checkpoint) · [Endpoint instructions](indexed-writer.md) · [Model-checking plan](model-checking-plan.md)

## Which cost belongs to a query?

[AHK02 §5.1, Theorem 5.2](../BIBLIOGRAPHY.md#ahk02) gives the explicit ATL target in terms of transitions and formula length. The argument charges linear game work per subformula. [LMO08 §3.1](../BIBLIOGRAPHY.md#lmo08) treats explicit concurrent games separately from succinct encodings. Our question here is how to charge the dense player fields of a particular representation before running the indexed evaluator.

Write q for states, k for players, p for atoms, m for total joint profiles and N for nodes of the decoded formula, counting occurrences. A player is active at a state if its menu there contains at least two actions. Write A for the sum of active counts over the states. In this implementation, preparing the directory takes exactly

    S = q(4k+6) + 3A + 1

mixed ticks. Once it is available, a query takes at most 469mN mixed ticks, independently of k. Both statements include halting tests. Only the second starts with a valid prepared directory. The supplied postorder program, word operations and indexed ports are part of the assumptions below.

## One row

[MenuCode](../ATL/Complexity/MenuCode.lean) starts at index k with an active count of zero. It reads a dense menu from right to left. The absolute position is needed later for coalition membership. Consider the row with sizes 1, 2, 1, 3, 1. Its two live entries in increasing storage order are (3,3) and (1,2). The prefix walk starts at height two, so it visits player 1 before player 3. Using live ranks 0 and 1 as player identifiers would change the coalition.

| Instructions | Count for a row with *a* active players |
|---|---:|
| Test, decrement the absolute index, load the radix, compare with one | 4k |
| Store the player, store the radix, increment the active count | 3a |
| Final test, load the stored successor length, add to volume, increment state number | 4 |
| Controller dispatch and publication of the row handle | 2 |

[MenuStep](../ATL/Complexity/MenuStep.lean) proves both branches, including the last decrement to zero. [MenuRow.path](../ATL/Complexity/MenuRow.lean) composes them in decreasing address order. It gives the exact first-halt time of the row program before the two controller ticks. [MenuTraffic.exactTransfers](../ATL/Complexity/MenuTraffic.lean) separately counts the executed opcodes. There are exactly k menu loads and 2a directory stores. The proof tracks the pending read between decrement and load and the stores already issued before the count advances. A zero-height row skips menu access and still reads its length. Zero players are allowed by this local interface. The reference games require positive k.

[MenuBanks.overlay](../ATL/Complexity/MenuBanks.lean) specifies a pair of word banks with a common live length. Every cell beyond the new prefix retains its old contents, even if an earlier row used a longer prefix. [MenuController.publish](../ATL/Complexity/MenuController.lean) changes just the selected row. [MenuSetup.path](../ATL/Complexity/MenuSetup.lean) sums the stored lengths and recovers m from the dense table. The construction clock q(7k+6)+1 needs only dimensions. The last tick tests for the end of the state table. For well-formed games the bound m+k covers the operands of the preparation trace. In particular every radix is bounded by the local number of profiles.

## Connecting to the evaluator

[MenuPorts.agree](../ATL/Complexity/MenuPorts.lean) identifies the new ports with the specification, including default values outside the live prefix. The width and traversal programs read the player and radix independently. Their calls use [MenuReader](../ATL/Complexity/MenuReader.lean) directly. There is no conversion loop building an array of paired entries. The old array is a witness in the legality proof of [MenuPipeline](../ATL/Complexity/MenuPipeline.lean). It is absent from the executable transition.

[MenuComparison.coupled](../ATL/Complexity/MenuComparison.lean) gives identical final projection registers, region memory and output bank with the same suffix duration for the two drivers. [MenuClock.difference](../ATL/Complexity/MenuClock.lean) therefore identifies the exact increase over the old block model as q(3k+4)+3A. This measures a change in the granularity of the accounting. The two drivers implement the same truth computation.

[MenuVolume.bound](../ATL/Complexity/MenuVolume.lean) proves A+q ≤ m by summing the active-directory size inequality. Preparation, one handoff, the formula schedule and projection then give the following bounds for the first halt T of the dense driver.

    q(4k+6)+1 ≤ T ≤ 4qk + 8q + 3m + 8 + (396m+62)N
                   ≤ 4qk + 477mN ≤ (4k+477)mN

[MenuAnswer.semantic](../ATL/Complexity/MenuAnswer.lean) covers every state and any adequate clock. For variable k, [MenuSize](../ATL/Complexity/MenuSize.lean) also gives the bound 2R + 477mN, where R is the sum of the encoded game row lengths. Each menu field occupies at least two bits, and R ≥ qp+2qk+m. This uses binary length as a size measure for the indexed driver. Parsing the bit string is a separate task.

## Separation for the dense driver

[MenuSeparation.exceeds](../ATL/Complexity/MenuSeparation.lean) quantifies over every natural constant c and arbitrarily prescribed positive m and N. Take m self-loops, one action per player at every state, k = cN+1 players and an atom under N−1 negations. There are exactly m profiles and no active directory entries. The formula requires no coalition masks. Nevertheless, for every initial memory and every clock up to cmN, [MenuAnswer.run](../ATL/Complexity/MenuAnswer.lean) returns no completed result. The driver is still preparing its directory.

Thus a bound uniform in k of the form cmN fails for this unconditional dense scan. This makes no lower-bound claim for ATL in general. Other representations or algorithms can avoid reading irrelevant fields. In particular the result does not contradict the game-solving argument in AHK02. Keeping k fixed also gives an immediate upper bound for this driver.

## Reusing a directory

[MenuCache.build](../ATL/Complexity/MenuCache.lean) returns the two banks per row, their live lengths and the volume. [MenuReuse.all](../ATL/Complexity/MenuReuse.lean) constructs one cache before quantifying over formulas, output states and scratch banks. The label and target views must agree with the source game. The menu field of the query input can contain arbitrary data. The intended game is still the one whose directory was prepared.

A cache is a semantic input. Swapping the sole active player in a two-player game preserves the volume, labels and destination arrays. It can change which coalition controls the choice. [MenuIdentity](../checks/MenuIdentity.lean) checks precisely this case. A caller wishing to evaluate the changed game must supply a directory valid for it.

For a valid cache the [query path](../ATL/Complexity/MenuQuery.lean) costs at most (396m+62)N + 5q + 6, including root projection. Since q ≤ m and N ≥ 1, the clock 469mN suffices. [MenuMeter](../ATL/Complexity/MenuMeter.lean) counts live transitions up to first halt. For a finite list of independent queries with a total of L decoded nodes, [MenuBatch.shared](../ATL/Complexity/MenuBatch.lean) bounds the sum of those counts, including one preparation, by

    4qk + 3q + 3m + 1 + 469mL.

The empty list still pays for the chosen preparation. The theorem sums individual calls. It excludes managing the list and compiling its formulas.

## Remaining assumptions

**Scope of this stage.** See the [subsequent indexed bound](ahk52.md) for MC-005. The row scan, graph, Boolean and projection programs use the bounded [word instruction set](../ATL/Complexity/WordISA.lean). Row handles, phase changes and formula fetch remain controller operations. The current model assumes separate banks with storage available, constant-time indexed access, stored lengths and bounded arithmetic including multiplication. The proof uses the existing scheduler bound Nq+N+8m+k+1 on checked operands. A separate account is needed for allocation, formula code, masks, label views and controller access. The constants above measure these particular traces. They do not predict the runtime of Lean's functional banks. The [binary P-completeness result](explicit-completeness.md) is independent.

## Native access experiment

A separate experiment used copies of Lean 4.33.1's generated C files. The [oracle](../checks/MenuOracle.lean) prepared 256 two-state games, then ran 4,096 nested queries after replacing the dense menus with forced ones. A control copy changed only the coalition loop from four iterations to zero. This retained all 256 preparations.

| Counted symbol | Preparation alone | With queries |
|---|---:|---:|
| MenuCode.menus (reduced arguments) | 1,024 | 1,024 |
| MenuCode.lengths (reduced arguments) | 512 | 512 |
| MenuController.tick | 10,496 | 10,496 |
| MenuReuse.run | 0 | 4,096 |
| MenuSchedule.tick | 0 | 7,434,566 |
| DenseMachine.tick | 0 | 0 |

To reproduce, use the [native build recipe](staged-predecessor.md#reproducing-the-native-diagnostic) and the [diagnostic](../checks/MenuOracle.lean). Compile the imported module objects at optimisation level zero and the diagnostic at level one. For each of the six symbols, instrument one exported definition in a temporary copy of its module with a separate counter incremented at function entry. For the two MenuCode functions select the names ending in `menus___redArg` and `lengths___redArg`. Link the instrumented copies in place of their originals, print counters at process exit and compare the ordinary output to the unmodified run.

In this experiment all observed dense menu and row-length calls were accounted for by preparation. These are counts of generated functions for particular inputs and compiler settings. They do not measure memory traffic at the hardware level. The [opcode theorem](../ATL/Complexity/MenuTraffic.lean) and [semantic reuse theorem](../ATL/Complexity/MenuReuse.lean) have separate proofs in Lean.

## Subsequent refinement

The [formula compiler and fetch program](formula-fetch.md) start from a syntax tree and retain the same game directory. The old 469mN clock above takes a prepared array of full instructions. The new query clock counts tag and payload fetches explicitly.
