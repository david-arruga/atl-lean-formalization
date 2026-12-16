# Strategic worklists and Boolean instructions

[Proof plan](model-checking-plan.md) · [Verification](../PROGRESS.md#strategic-worklist-checkpoint) · [Prior X program](strategic-next.md)

## Result and assumptions

[TemporalPath.path](../ATL/Complexity/TemporalPath.lean) bounds a G or strong U call by **63V + 78E + 6q + 58** ticks from the two endpoint banks. V is the number of vertices, E the number of edge occurrences and q the number of original states. For [the direct writer](direct-endpoints.md), V ≤ 2m, E = 2m and q ≤ m, where m counts all joint profiles. The resulting bound is **288m + 58**. It includes both indices, the worklist, access to the child region and publication of the result row.

[AHK02 §5.1, Proposition 5.1 and Theorem 5.2](../BIBLIOGRAPHY.md#ahk02) motivate a linear game computation per temporal subformula. [LMO08 §3.1](../BIBLIOGRAPHY.md#lmo08) treats explicit concurrent games. Our implementation uses indexed banks, explicit stack slots and instruction simulations. Its constants belong to these choices. The classification of [binary model checking](explicit-completeness.md) is independent.

The call uses [WordISA](../ATL/Complexity/WordISA.lean) with bounded natural words, a fixed register file, single-word transfers and constant-time in-range arithmetic. The enclosing controller charges one tick for each fixed handoff between phases. A port change selects a different bank handle. Banks are separate logical arrays. Storage is assumed available. The [scheduler](../ATL/Complexity/StrategicScheduler.lean) supplies a nonempty operand stack for G and two live references for U. All completed rows contain canonical bits. The initial scratch rows and all counter banks may contain arbitrary data.

## Two indices without aliasing

The X code already contains the forward index. Its indexed label ordinarily starts the X passes. [IndexReturn](../ATL/Complexity/IndexReturn.lean) makes that label a local halt. In the previous simulation each kernel transition took at most two instructions. Checking the entry and the first intermediate label therefore rules out a premature return. This lets both passes reuse the same instruction sequence.

[DualPass](../ATL/Complexity/DualPass.lean) carries the inactive rows unchanged. First it writes outgoing lists. Then it exchanges the two endpoint ports and selects the incoming rows for writes. [DualLayout.path](../ATL/Complexity/DualLayout.lean) recovers both ordered graph lists. Each pass takes at most twice the earlier 3V+11E+2 index bound plus one size load and one return. Combined cost is at most 12V+44E+12. Equal endpoints in different slots retain separate links and contribute separately to the degree.

## Why the counter tests work

[WorkCode](../ATL/Complexity/WorkCode.lean) uses two input ports for outgoing degree and the child region. The four row ports provide incoming heads, degrees, links and items. The last three carry seen bits, pending counts and stack entries. This allocation reuses the register machine with a different set of handles. The outgoing adjacency still exists, although only its degree is needed here.

Initially each vertex has pending count equal to its outdegree. Seeding puts vertex zero at the top. On a pop, a marked vertex is skipped. Otherwise the program accepts a target immediately. At a vertex controlled by the attracting side a decrease below the original degree witnesses at least one successful successor. On the opposing side all successors must succeed, so pending must be zero. These tests are related to the verified [counter criterion](../ATL/Complexity/CounterMirror.lean) by [WorkChoice](../ATL/Complexity/WorkChoice.lean).

| Objective | Target at original states | Original vertex | Proposal vertex | Output |
|---|---|---|---|---|
| Strong U | Goal bit | Some | All | Seen |
| G | Complement of child bit | All | Some | Complement of seen |

An auxiliary vertex is never a target. The original-state cutoff prevents a read beyond the child row. For G the responder sees the proposal and searches for a violation. This argument does not grant one simultaneous counterstrategy independent of the proposal. For U the writer redirects each response at a false guard to its source. An immediate goal still wins, even where the guard fails. A false guard outside the goal prevents later progress. The [guarded writer proof](../ATL/Complexity/GuardedRead.lean) and [semantic transfer](../ATL/Complexity/SparseTemporal.lean) justify this implementation of the restriction in the source argument.

A successful pop reserves the whole incoming degree above the remaining stack. Notifications follow the links and fill the reservation downwards. This preserves the reference order, including duplicates. A delivery changes the pending count and writes one stack slot. The [old potential](../ATL/Complexity/CounterTrace.lean) charges both the delivery and its subsequent pop. [WorkCanonical](../ATL/Complexity/WorkCanonical.lean) constrains only the cleared suffix during initialisation and proves canonical final marks despite arbitrary starting values.

## Accounting and composition

| Component | Tick bound | Justification |
|---|---:|---|
| Operand setup | 5 | Resolve one reference and both row offsets. U skips its guard slot. |
| Two directional indices | 12V+44E+12 | Two bounded calls with different write destinations |
| Worklist | 51V+34E+35 | One size load plus at most 17 instructions for each of at most 3V+2E+2 old transitions |
| Projection | 6q+3 | Initialise, copy or complement each original mark, test the end and install the new reference |
| Phase changes | 3 | Enter the index, counter and copy phases |

[WorkSimulation](../ATL/Complexity/WorkSimulation.lean) expands seeding to seven instructions per vertex, a nonempty pop to at most seventeen and a live delivery to eight. [TemporalStore](../ATL/Complexity/TemporalStore.lean) proves equality of the whole new stack memory with the functional push. U consumes the upper guard and the goal below it. G consumes only the upper child. [TemporalDispatch](../ATL/Complexity/TemporalDispatch.lean) discharges the input hypotheses from the actual writer and live stack.

[BooleanReturn](../ATL/Complexity/BooleanReturn.lean) covers atoms, negation and disjunction in at most 9q+11 instructions each. The atom port is a view of one label column. The model assumes a single indexed lookup of that column at an original state. A fresh row prevents partial writes from affecting either child. The final reference and logical height are both computed by instructions.

[StrategicExpansion](../ATL/Complexity/StrategicExpansion.lean) links all six constructors. Each strategic occurrence pays a fetch, the writer allowance 10m+1, the graph allowance at most 288m+58 and two transfers. This gives 298m+62 per occurrence, also covering local instructions and the [smaller X call](strategic-next.md). The [integrated path](../ATL/Complexity/StrategicPath.lean) starts at dense setup and ends at the last output test. For k players and ℓ nodes its mixed bound is

$$qk+7q+8+(298m+62)ℓ.$$

The inclusive bound on certified words is ℓq+ℓ+8m+k+1. [StrategicAnswer.semantic](../ATL/Complexity/StrategicAnswer.lean) recovers satisfaction at every state for every sufficient external clock. The theorem assumes indexed game data and indexed child-before-parent code representing a well-formed game and formula.

**Scope of this stage.** See the [subsequent indexed bound](ahk52.md) for MC-005. The previous X-only driver charged a whole G or U solve as one macro transition. The larger coefficient now covers the work inside them. Dense preparation, sparse endpoint production, mask and guard access during writing, controller operations and storage conventions still require a common primitive accounting model. In particular the qk setup term can dominate for variable k. No runtime guarantee for persistent Lean closures follows from the array model.

## Experiments and distinguishing cases

[DualWork](../checks/DualWork.lean) starts the two directions with different garbage values. On six raw graphs it checks the observed 4V+11E+6 transitions per direction, follows all links in order, compares degrees, checks sentinels and inspects every work bank through V+E+1. Eight objective and child combinations per graph cover both polarities. The largest observed stack pointer was 65 on 64 identical incoming occurrences and 64 on a 64-vertex chain. The corresponding maximum counter-program counts were 882 and 2,874. These are finite observations. The general upper bounds above allow more steps.

[StrategicTruth](../checks/StrategicTruth.lean) uses a direct Boolean oracle on every binary two-state two-player table. In a two-state game with a singleton goal, a strategy winning from outside must be able to force entry in one move. Otherwise the opponent can keep the play outside. The dual safety test uses the same two-state restriction. These simplifications serve only as an independent diagnostic oracle. The library proof covers arbitrary finite games.

[StrategicControl](../checks/StrategicControl.lean) uses 16 states, 64 singleton menus, a guard false at the goal and a formula containing all six constructors. It tests a chain ending at state 15 and the same labels on disconnected loops. On the chain every state satisfies the formula. On the loops only state 15 does. The first halts occurred at 7,932 and 6,597 mixed transitions respectively. One tick less produced no answer. Each output was read 1,024 more times.

A scratch build with counters on generated C function entry gave the following totals. Each control run includes its one-tick-short trial. The two control cases are summed.

| Entry | Control with 2,048 reads | Control with zero extra reads | Mixed fixtures |
|---|---:|---:|---:|
| StrategicScheduler.tick | 24,486 | 24,486 | 730,236 |
| TemporalCPU.tick | 15,966 | 15,966 | 515,070 |
| WordISA.tick | 23,712 | 23,712 | 686,100 |
| RegionBank.collect | 0 | 0 | 0 |
| EndpointRegion.next | 0 | 0 | 0 |
| EndpointRegion.solve | 0 | 0 | 0 |
| CounterSolve.run | 0 | 0 | 0 |

Counts at different nesting levels overlap and cannot be added. In contrast to the earlier [X-only driver experiment](strategic-next.md#diagnostic-counts), the mixed fixture no longer invoked the older counter routine. The proof still uses it as a reference. To reproduce, instrument copies of the generated C as in the earlier experiment, counting the reduced-argument body of WordISA.tick and excluding wrappers. In a scratch control variant set the outer read repetition count to zero. Retain the short-clock check. Use [StrategicMixed](../checks/StrategicMixed.lean) for the last column. This is a sharing check for this toolchain, with no assertion of linear wall time.

## Negative controls

[WorkMutations](../checks/WorkMutations.lean) substitutes one instruction in a separate diagnostic. Each original state has a single proposal with two responses. For each of 16 response tables, the test uses four guards for U and one unrestricted G case, each with four child regions. This gives 320 calls and 640 original-state bits per variant. It checks the truth bits against direct two-state conditions. It also compares all 13 stack cells from zero through V+E against the earlier counter implementation, including cells no longer live.

| Change | Wrong truth bits | Changed final stacks |
|---|---:|---:|
| Unchanged program | 0 | 0 |
| Skip the objective test | 360 | 226 |
| Reverse auxiliary ownership | 48 | 104 |
| Stop delivery after the first link | 40 | 204 |
| Reserve outgoing instead of incoming degree | 10 | 114 |
| Ignore the original-state cutoff | 256 | 228 |
| Leave the write cursor fixed | 0 | 204 |

All calls terminated within the original allowance on this fixture. Removing the cutoff also caused 686 extra reads outside the child interval. A first version of the test observed only truth, termination and child accesses. It missed the stationary cursor. Adding the stack comparison detected a difference on 204 calls. That observation shows a failure of exact simulation on these cases. It does not show a truth error for that variant.

## Subsequent refinement

The [indexed writer](indexed-writer.md) replaces the old endpoint blocks with row programs. Its integrated schedule reuses the graph programs and Boolean instructions above. Their individual bounds are unchanged.
