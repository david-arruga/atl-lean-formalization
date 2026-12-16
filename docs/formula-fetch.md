# Formula compilation and fetch

[Catalogue](../THEOREM_CATALOGUE.md#formula-compilation-and-fetch) · [Verification](../PROGRESS.md#formula-fetch-checkpoint) · [Menu preparation](menu-preparation.md) · [Proof plan](model-checking-plan.md)

## Result and cost model

[AHK02 §5.1, Theorem 5.2](../BIBLIOGRAPHY.md#ahk02) gives the reference upper bound in terms of game transitions and formula length. Its proof charges linear game work per subformula. [LMO08 §3.1](../BIBLIOGRAPHY.md#lmo08) treats explicit concurrent games separately from succinct descriptions. The results here describe one implementation with indexed banks. Its clocks, code layout and lower-bound example are specific to that implementation.

Let q count states, k players, p atoms in the signature and m joint profiles across all states, including equal destinations. Let N count nodes of the decoded syntax tree with multiplicity, t strategic occurrences and a atom occurrences. Put w = indexWidth(p). The binary formula payload has length

    L = 3N + kt + wa.

[TreeCost.payload](../ATL/Complexity/TreeCost.lean) proves this equality for the existing encoding. N and L need separate names when a single strategic occurrence carries a long explicit mask.

| Input available at the start | Clock in mixed ticks |
|---|---:|
| Syntax tree to indexed program alone | Exactly 5N + (4k+2)t + 1 |
| Indexed program and prepared game | At most 477mN |
| Indexed program and dense game | At most 4qk + 485mN |
| Syntax tree and prepared game | At most 4L + 2 + 477mN |
| Syntax tree and dense game | At most 4L + 2 + 4qk + 485mN |

The last two clocks include one transfer from the compiler to the evaluator. [TreeAnswer.all](../ATL/Complexity/TreeAnswer.lean) gives one game cache before quantifying over the formulas, banks and queried states. [TreeAnswer.denseAnswer](../ATL/Complexity/TreeAnswer.lean) covers a dense game starting with arbitrary old directory and program storage. Both return the truth of the original formula with pure perfect-information strategies and state-history recall. The stronger region statement [TreeAnswer.agree](../ATL/Complexity/TreeAnswer.lean) preserves the output tail. The entire tree driver uses a single external clock. It does not traverse the formula to obtain a time allowance during execution.

**Interpretation of the size measure.** Since L ≥ 3N and m ≥ 1, the prepared-game clock above is O(mL) in this mixed model even with variable k. For dense games retain the additive 4qk. These are arithmetic consequences of the displayed inequalities. Identifying this payload with a particular literature convention requires a separate representation argument. The [indexed theorem](ahk52.md) also uses a complete cost model for the controller and access assumptions.

## What is actually stored?

Each occurrence gets its own prefix address j, starting at zero. Two word banks hold a constructor tag and a payload. A third family of banks holds explicit mask rows.

| Constructor | Tag | Payload |
|---|---:|---|
| Atom | 0 | Atom identifier |
| Negation | 1 | 0 |
| Disjunction | 2 | 0 |
| Strategic X | 3 | Mask row j |
| Strategic G | 4 | Mask row j |
| Strategic U | 5 | Mask row j |

[TreeBuilder](../ATL/Complexity/TreeBuilder.lean) opens one node at a time and prepends at most two child handles to a frontier. The left child is opened first. [TreeStream.expose](../ATL/Complexity/TreeStream.lean) relates this action to the constructor sequence. The flattened list is a proof device. [TreeCompile.lift](../ATL/Complexity/TreeCompile.lean) transfers the clock and legality of the stream implementation back to the actual tree traversal.

One occurrence takes a dispatch, two word stores, one increment and a return. For a strategic occurrence a [mask program](../ATL/Complexity/MaskWords.lean) performs k iterations of a test, load, store and increment. A final test and return add two ticks. The compiler tests for an empty frontier once at the end. [MaskTraffic.exactTransfers](../ATL/Complexity/MaskTraffic.lean) separately counts exactly k source loads and k destination stores on the executed copy path. Unused payloads, stale directory entries and dirty input banks need no preliminary clearing. [PrefixAppend.outside](../ATL/Complexity/PrefixAppend.lean) preserves the banks beyond the emitted interval.

## Why the address decreases

For logical result row i, [PrefixFetch](../ATL/Complexity/PrefixFetch.lean) tests i < N before forming N−1−i. A successful call uses that test, two subtractions and two loads. The failed test reaches the stop label directly. [PrefixImage.matches_code](../ATL/Complexity/PrefixImage.lean) proves that the addressed occurrence agrees with the previous postorder program. [PrefixCompile.loaded](../ATL/Complexity/PrefixCompile.lean) relates the order to the binary instruction parser on a well-formed payload.

For U(A,f,g), the compiler emits the parent, f and g. Reverse execution finishes g before f, leaving the guard f above the goal g. [PrefixUntil.operands](../ATL/Complexity/PrefixUntil.lean) identifies both live references in the region stack after executing the children from an empty stack. A goal true at time zero suffices even if the guard is false. Exchanging the atom payloads is therefore observable on self-loops with distinct labels.

[FetchControl.dispatch](../ATL/Complexity/FetchControl.lean) binds a view of one mask row. Each later player lookup uses the absolute index supplied by the active directory. It constructs no vector on fetch. [FetchQuery.coupled](../ATL/Complexity/FetchQuery.lean) proves that the prepared query ends with identical projection registers, region memory and output bank. Its duration exceeds the old array-based query by exactly 6N+2. This accounts for a call and a return around each fetch and removes the old single transition per fetch. [TreeMeasured.difference](../ATL/Complexity/TreeMeasured.lean) adds compilation and its handoff. The exact increase from the old prepared query to the tree driver is

    11N + (4k+2)t + 4.

This compares two abstract clocks. It gives no measured speed ratio for generated code.

## The single-mask experiment and its generalisation

[TreeScale](../checks/TreeScale.lean) fixes one state, a forced move for every player and X with an empty coalition over one atom. The game has one profile for every signature. Going from 1 to 128 players increased compilation from 17 to 525 ticks, while the query on the resulting program remained at 147 ticks. The full prepared-game run took 165 and 673 ticks, respectively.

[TreeSeparation.exceeds](../ATL/Complexity/TreeSeparation.lean) proves a more general statement. For every natural c and any prescribed positive m and N ≥ 2, take m forced loops, k = cmN+1 players and a single empty-coalition X above an atom with N−2 negations. There is only one strategic occurrence. For every clock up to cmN this driver is still compiling. The result holds even when the game cache already exists. The proof uses the compiler path before any game access, so it actually quantifies over arbitrary caches.

This is a cost of copying explicit masks. It places no lower bound on algorithms allowed to retain source handles or use other input representations. In particular it says nothing against the reference bound expressed in formula length. The earlier [menu separation](menu-preparation.md#separation-for-the-dense-driver) isolates a different cost, scanning all players in every state even for an atom.

## Remaining assumptions

**Scope of this stage.** See the [subsequent indexed bound](ahk52.md) for MC-005. Live word instructions check their operands. The combined bound for those checks is Nq+N+8m+k+p+6. Several transitions still operate on handles. In particular, opening a syntax node, pushing child references, binding ports, selecting a label column and handing control between programs are controller actions. The model assumes reserved separate banks, indexed access and constant-time bounded arithmetic including multiplication. The representation predicate is a precondition for queries on raw images. The tree compiler establishes it from well-formed syntax.

[TreeMeasured.sizeClock](../ATL/Complexity/TreeMeasured.lean) also gives 4 times the encoded input length plus 2+485mN as a sufficient clock for this game's own formula. It uses binary length as a size measure. The tree driver starts with indexed game data and structured syntax. The [binary classification](explicit-completeness.md) has its own parser, machine and proof.

## Native access experiment

Temporary copies of the generated C files were instrumented for [TreeOracle](../checks/TreeOracle.lean). The 4,096 calls split equally between a three-node G formula and a four-node U formula. Each has two strategic occurrences and k = 2. Thus the run covers 14,336 nodes and 8,192 masks. Each game is prepared once.

| Generated function | Observed calls | Cross-check |
|---|---:|---|
| TreeBuilder.tick, reduced arguments | 157,696 | 5 × 14,336 + 10 × 8,192 + 4,096 |
| MaskWords.source | 16,384 | Two bits per mask |
| PrefixFetch.start | 18,432 | One per node and a terminal call per tree |
| FetchControl.dispatch | 14,336 | One per node |
| MenuCode.menus, reduced arguments | 1,024 | 256 games × 2 states × 2 players |
| TreeStream.expand, TreeBuilder.view, PrefixAppend.emit and RegionRoot.code | 0 each | No observed calls to the selected specification functions |

The ordinary output matched the original run. For a second check, [TreeLayout](../checks/TreeLayout.lean) compiles every tree twice, once with a clock one tick short. Its 255 trees have nine nodes and four strategic occurrences each. Over all masks for k from zero through seven the sum of k is 1,538. The measured 76,501 compiler ticks equal 107 × 255 + 32 × 1,538. The 12,304 mask source calls equal 8 × 1,538.

To reproduce, use the [native build recipe](staged-predecessor.md#reproducing-the-native-diagnostic) with the import closure of ATL.Complexity.TreeMeasured. Use Lean 4.33.1 and compile imported objects at optimisation level zero. In temporary copies add a separate counter increment to each selected exported definition at function entry. Use the generated suffix `___redArg` for TreeBuilder.tick, MenuCode.menus, PrefixAppend.emit and RegionRoot.code. Link the modified objects in place of their originals, compile the diagnostic at level one and print counters on process exit. Compare ordinary output separately. The observations concern specific generated symbols and inputs. Only the Lean proofs give general results about the abstract machines.

## Subsequent refinement

[Flat label addressing](label-addressing.md) replaces the supplied atom column with explicit word instructions. It preserves the sufficient tree clocks above when the flat bank is supplied and gives a separate bound for conversion from nested vectors.
