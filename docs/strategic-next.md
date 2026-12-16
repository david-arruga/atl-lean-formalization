# Strategic X in primitive indexed instructions

[Plan](model-checking-plan.md) · [Direct endpoint producer](direct-endpoints.md) · [Verification](../PROGRESS.md#strategic-x-checkpoint)

## The claim

Given prepared endpoints for a graph with V vertices, E edge occurrences and q original states, the [X subroutine](../ATL/Complexity/NextExecution.lean) finishes within

$$24V+36E+18q+18$$

primitive instructions. This includes locating the child, rebuilding the forward index, storing one conjunction per vertex, computing all original answers and replacing the top stack reference. [NextResult.exactStack](../ATL/Complexity/NextResult.lean) identifies the **whole** resulting stack memory, including unused addresses. With the verified writer, V ≤ 2m, E = 2m and q ≤ m give the bound 138m+18 from the endpoint banks. Here m counts joint profiles across all states with multiplicity.

[AHK02 §5.1 and Theorem 5.2](../BIBLIOGRAPHY.md#ahk02) give the target of linear work per subformula on explicit games. [LMO08 §3.1](../BIBLIOGRAPHY.md#lmo08) treats the explicit concurrent predecessor problem. The program, storage layout, instruction counts and simulation are implementation results of this repository. The coefficient 138 belongs to the program and the estimates below. It is an upper bound with no optimality claim.

## Why two passes

For each state the coalition needs **some** proposal whose **every** compatible response reaches the child region. The [numeric graph](sparse-regions.md) has an original-to-proposal edge and a proposal-to-response edge per profile. Several profiles can pick the same proposal. Calling a scan of all its responses from each incoming occurrence could repeat a long scan many times.

The first pass conjoins the child bits at all outgoing destinations of each vertex and stores one word per vertex. A destination outside the original states supplies false without reading the child. Only the conjunctions for proposals matter to the second pass. This pass disjoins the stored bits reached from each original state. A graph with no outgoing occurrences has empty conjunction true and empty disjunction false. Such rows exercise the generic graph code even though the game itself has nonempty menus. The proof uses the exact ordered occurrence lists, so loops and repeated responses need no special case. On a simultaneous matching game one player alone cannot force equality against both possible responses. Disjoining individual response bits would incorrectly grant this ability.

## Machine and access contract

[WordISA](../ATL/Complexity/WordISA.lean) provides seven mutable word registers, five read-only parameters and two constants. Its nine ports name endpoints, heads, degrees, links, items, stack identifiers, result bits and temporary bits. [NextCode](../ATL/Complexity/NextCode.lean) has finite control. Each instruction performs a jump, comparison with two successors, binary register operation, single indexed read or single indexed write. Register operations include natural addition, truncated subtraction, multiplication and Boolean conjunction or disjunction with one encoding true. All successors are fixed by the code. The halt label has no live tick. Operand and result checks are proof predicates. They incur no dynamic validation in this model.

A word holds any value from zero through the inclusive bound. Arithmetic on in-range words and random access to a bank cell cost one instruction each. Bank identities and array handles are separate from logical addresses. No instruction reads an entire variable-size bank. The model assumes available storage and makes no running-time claim about the closure representation of a functional update in Lean.

For N indexed instructions, [NextInterface](../ATL/Complexity/NextInterface.lean) uses Nq+N+2m for the X call. A live frame points strictly below the fresh row, and all completed bits are canonical. Setup reads the top reference, computes its row offset and the fresh offset by multiplication, and starts the index. The subroutine overwrites no previous bit row. Only the top reference changes. The address proof permits old contents above the live prefix and arbitrary initial scratch contents. It does not require an initialisation sweep over unused cells.

## Deriving the bound

| Component | Primitive upper bound | Why |
|---|---:|---|
| Entry | 5 | Subtract, read, two multiplications and index initialisation |
| Forward index | 6V+22E+4 | At most two instructions per transition of the earlier 3V+11E+2 path |
| Jump to conjunctions | 1 | Static call site |
| Both sweeps | 14E+18V+18q+5 | Two pass bounds with an intervening jump |
| Return | 3 | Leave the second pass, locate the slot and install its new identifier |

[IndexSimulation](../ATL/Complexity/IndexSimulation.lean) encodes only the live registers at each index label and preserves both base registers. It splits the reset and equality tests. [IndexLift](../ATL/Complexity/IndexLift.lean) concatenates these local simulations. For a live link, [NextOperand](../ATL/Complexity/NextOperand.lean) checks the source cutoff before forming a child address. [FoldSimulation](../ATL/Complexity/FoldSimulation.lean) and [FoldLift](../ATL/Complexity/FoldLift.lean) expand a row of length d into at most 7(d+2) instructions. Entering the row, writing its bit and advancing require at most four more. A pass covering r distinct sources therefore uses at most 7E+18r+2, since their total outgoing length is at most E. [NextVectors](../ATL/Complexity/NextVectors.lean) supplies the completed first bank to the second pass.

The final [root projection](../ATL/Complexity/RootProjection.lean) costs exactly 5q+4 instructions. Three locate the row and initialise the cursor. Every position uses a test, address addition, load, store and increment. One last test halts. All later output slots are unchanged.

## From the input to the answer

[PathEmbedding](../ATL/Complexity/PathEmbedding.lean) preserves legal local paths up to their return boundaries. [NextScheduler](../ATL/Complexity/NextScheduler.lean) expands each X into the actual writer and instruction traces. Two transfer ticks are charged, plus one dispatch. Thus the per-occurrence allowance is (10m+1)+(138m+18)+3 = 148m+22. Other constructors still use an atomic scheduler transition. This distinction matters even for a formula containing no X.

[NextDriver](../ATL/Complexity/NextDriver.lean) runs preparation, the schedule and output projection in one transition system. Its indexed input includes menus, ordered successor arrays, labels and compatible child-before-parent code with directly accessible masks. The theorem quantifies over tables and code representing any well-formed game and formula in the reference signature. A variation in the external clock does not affect the answer once the bound is met. Setup discovers m from stored array lengths.

For k players and ℓ syntax nodes the path uses inclusive word bound ℓq+ℓ+8m+k+1 for the certified components. The **mixed transition** bound is

$$qk+7q+8+(148m+22)ℓ.$$

This sums q(k+2)+1 setup steps, two handoffs, at most (148m+22)ℓ+1 schedule steps and 5q+4 projection steps. [NextAnswer.first](../ATL/Complexity/NextAnswer.lean) proves first halt and [NextAnswer.semantic](../ATL/Complexity/NextAnswer.lean) connects a projected word to satisfaction at every state.

**Scope of this stage.** See the [subsequent indexed bound](ahk52.md) for MC-005. In particular one G or U macro can contain an entire graph solve. The mixed bound cannot be interpreted as primitive time. The previous [selected charges](direct-endpoints.md#what-the-bill-means) count different work. Future refinements must charge the remaining macros, writer and dense setup, supply code and input access contracts, account for storage and connect controller handoffs to primitive instructions. The binary P-completeness theorem is independent of these implementation choices.

## Diagnostic counts

[NextTicks](../checks/NextTicks.lean) predicts a first halt for six raw graphs, independently of the upper-bound calculation. Write R for the number of edges ending at an original state and S for the number starting at one. The observed instruction count matched

$$10V+17E+R+7q+5S+18.$$

The reset loop uses four steps per vertex and installation uses eleven per edge. Each conjunction row has six fixed steps and each disjunction row seven. Each edge in the first sweep uses six steps plus one if the child is read. Each edge scanned in the second sweep uses five. The diagnostic checks the resulting formula and the number of transfers. The general Lean theorem is the upper bound above. No exact-time theorem for this expression is claimed.

[NextControl](../checks/NextControl.lean) runs a 16-state chain with 64 forced players. Three nested X operators test whether the last state is reached in three moves. Exactly the last four states satisfy the formula. The first halt was at 4,667 mixed transitions. The diagnostic also runs with 4,666 ticks and requires the result to be absent.

To check sharing outside the functional proof, we counted generated C function entries in separate scratch builds of that diagnostic, first with the 128 repetitions of all 16 output lookups and then with zero repetitions. Both builds retained the one-tick-short run. In Lean 4.33.1 the versions agreed on 9,333 driver ticks, 7,048 scheduler ticks, 6,707 primitive ticks and two ordinary region copies. The primitive total is twice three calls of 1,090 instructions plus the complete and truncated projections of 84 and 83 instructions. No call to the older EndpointRegion.next or CounterSolve.run occurred.

For [NextMixed](../checks/NextMixed.lean) the same probe observed 127,346 primitive ticks and 404 counter calls. The earlier vector-level X implementation had zero calls. The 1,654 ordinary region copies correspond to 1,816 syntax occurrences less 162 X calls that write their answers directly. These are finite observations on generated code. For reproduction, increment counters on entry to NextDriver.tick, NextScheduler.tick, the reduced-argument body of WordISA.tick, RegionBank.collect, EndpointRegion.next and CounterSolve.run, excluding wrappers. Link the modified copies in place of their normal objects using the [native diagnostic recipe](staged-predecessor.md#reproducing-the-native-diagnostic).

## Negative controls

[NextMutations](../checks/NextMutations.lean) changes one instruction at a time in a separate diagnostic. It uses two original states and two proposals. Each state points twice to its proposal, which has two responses. Varying all four binary responses and the four child regions gives 64 cases per program. The test inspects the designated output slots directly, in addition to the child, temporary bank, references and access trace.

| Instruction change | Wrong output bits out of 128 | Other evidence |
|---|---:|---|
| None | 0 | All checks passed |
| Ignore the original-state cutoff | 0 | 256 reads outside the child row and 128 incorrect temporary checks |
| Use OR in the first fold | 80 | 128 incorrect temporary checks |
| Use AND in the second fold | 48 | The first pass remained correct |
| Read the current row instead of its destination | 48 | The first pass remained correct |
| Write to the child row | 80 | 32 child bits overwritten with a different value |
| Skip the top reference update | 0 | The stack still pointed to the old row in all 64 cases |

Two altered programs passed every direct output check. Their failures explain why the specification also constrains intermediate data, access patterns and stack references. A wrong pointer can hide a correct new row from the next instruction. The cutoff protects the child interval even when the second sweep never uses the affected conjunctions. These diagnostic changes have no effect on the library program.

## Subsequent refinement

The [strategic worklist driver](strategic-worklist.md) replaces the atomic G, U and local branches above with word programs. Its transition allowance counts additional work. The original X program and its bound remain unchanged.
