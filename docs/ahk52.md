# ATL model checking in O(mℓ) indexed time

[Lean theorem](../ATL/Complexity/AHK52.lean) · [Executable witness](../ATL/Complexity/ActiveAnswer.lean) · [Catalogue](../THEOREM_CATALOGUE.md#model-checking) · [Audit](../PROGRESS.md#indexed-time-checkpoint)

## The result

For classical ATL on explicit finite concurrent games, a single indexed algorithm computes the entire truth region in time at most C m ℓ. Here m counts **joint moves with multiplicity**, and ℓ counts **constructor occurrences** in the input formula. Each state has at least one joint move. Consequently 1 ≤ q ≤ m for q states. A formula has at least one constructor.

[AHK52.modelChecking_linear](../ATL/Complexity/AHK52.lean) places C after the fixed operation prices and before the quantifiers over games, formulas, presentations and scratch. It works for all positive player and proposition counts. Its input has indexed successor rows, a directory of nontrivial local menus, flat labels, prefix instructions and mask references. These are input conventions. The proof does not assume the truth of any subformula on entry.

[AHK52.dense](../ATL/Complexity/AHK52.lean) gives a second algorithm starting with dense indexed game rows and a syntax tree. It pays for constructing the directory, flattening labels and compiling the formula. Its product bound holds for every fixed upper bound on the number of players and propositions. The [uniform bound](../ATL/Complexity/ModelCheckingDense.lean) below states the extra terms for varying signatures.

The [P-completeness proof](explicit-completeness.md) concerns a binary language with a validation requirement. [AHK52.classification](../ATL/Complexity/AHK52.lean) pairs the two results without identifying their machines. The indexed time theorem does not claim linear time on a sequential bit tape.

## Check the theorem

In a checkout with the pinned Lean toolchain, run `lake build`. Save this snippet as a temporary Lean file and run it with `lake env lean`.

```lean
import ATL.Complexity.AHK52
open ATL.Complexity

#check AHK52.modelChecking_linear
#print AHK52.LinearTime
#print ActiveInput.Represents
#print ModelChecking.Indexed
#print IndexedTime.Within
#print ATLBound.Solves
#print ATLBound.Region
#check ModelChecking.executable
#check AHK52.dense
#check ModelCheckingDense.uniform
#check AHK52.classification
#print axioms AHK52.modelChecking_linear
```

[Solves](../ATL/Complexity/ATLBound.lean) provides a legal execution path and its first halt. For every sufficient fuel value the executable routine returns the same bank and its live transition count is the path length. On the first q words the result is Boolean and equals one exactly at states satisfying the formula. Every later output word keeps its initial value. [Within](../ATL/Complexity/IndexedTime.lean) charges the trace up to that first halt. Determinism precludes choosing a shorter fictitious time. [ActiveAnswer.evaluate](../ATL/Complexity/ActiveAnswer.lean) needs only two input headers to set fuel, the directory volume and the image length. It never evaluates the reference semantics to choose the answer or the clock.

## Comparison with the sources

[Alur, Henzinger and Kupferman 2002](../BIBLIOGRAPHY.md#ahk02), [§2.1, p. 678](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=7), measures transitions by the sum of the products of the local menu sizes. The discussion of game size fixes the proposition alphabet. [Figure 3, Proposition 5.1 and Theorem 5.2, pp. 694–695](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=24) reduce the upper bound to processing formula regions and solving linear-size turn-based objectives. [Laroussinie, Markey and Oreiby 2008, §3.1](../BIBLIOGRAPHY.md#lmo08) distinguish explicit CGSs from other representations. These results concern original ATL, with X, G and strong U. They do not give our bank layout, prices or numerical constants.

| Source argument | Formal witness | Difference worth checking |
|---|---|---|
| Process dependencies before parents | [PrefixImage.order](../ATL/Complexity/PrefixImage.lean), [PrefixUntil.operands](../ATL/Complexity/PrefixUntil.lean) | Repeated occurrences may each be evaluated. Their count is still ℓ. |
| Compute a controllable predecessor | [Strategic X](strategic-next.md) | Conjoin replies for each proposal, then disjoin proposals. Preserve repeated targets. |
| Solve safety and reachability in the split game | [Strategic worklist](strategic-worklist.md), [indexed writer](indexed-writer.md) | G uses the responding player's attractor. Guarded U redirects forbidden moves to a loop and still accepts a goal at time zero. This avoids an ambiguous restriction that could remove a losing reply. |
| Sum linear work over the formula | [ActiveBound.solve](../ATL/Complexity/ActiveBound.lean), [ModelChecking.linear](../ATL/Complexity/ModelChecking.lean) | The clock includes fetching, calls, returns and all q output stores. |
| Allow ordinary formula length | [FormulaLength.linear](../ATL/Complexity/FormulaLength.lean) | Any length dominating the occurrence count works, including the repository payload bits. A DAG with shared nodes needs its own size argument. |

This is a proof of the indexed upper bound by an explicit witness. The paper does not prescribe a machine instruction set. The separate binary proof uses its own reduction. The bundled classification does not assert every strengthening about restricted target classes in the article.

## What the indexed machine charges

[IndexedCost](../ATL/Complexity/IndexedCost.lean) partitions live transitions into control, branch, arithmetic, multiplication, read and write. Each costs one plus an arbitrary fixed natural surcharge for that class. Initial binding and final observation each cost one control operation. [IndexedMeter](../ATL/Complexity/IndexedMeter.lean) proves that the weighted cost of n transitions is bounded by the common price ceiling times n+2, and is exactly n+2 for zero surcharges.

* A bank is an individually addressable array of words. A load or store transfers one word. [FinitePorts](../ATL/Complexity/FinitePorts.lean) proves the single-cell frame law across all nine ports. [FiniteInstruction.trace](../ATL/Complexity/FiniteInstruction.lean) projects a legal word program onto finite banks with the same step count. Clipping unused data cannot affect a legal load.
* A control operation selects a finite branch or rebinds a fixed tuple of registers and references. In the [row controller](../ATL/Complexity/ActiveRows.lean) this includes binding one successor row, two directory banks and a mask view. In the [scheduler](../ATL/Complexity/ActiveSchedule.lean) it includes transferring a result bank and selecting a subprogram. A word load through a view performs a bounded number of indexed operations. A control tick never traverses an entire row, mask, objective or formula.
* The dense variant additionally opens one tagged constructor by reference, removing one pending reference and installing at most two children. [TreeFrontier.bound](../ATL/Complexity/TreeFrontier.lean) bounds the pending list by ⌊(ℓ+1)/2⌋. Copying mask words is separately charged. The indexed variant never opens a syntax node.
* Work banks are separately addressable and available on entry. The model permits binding a fresh default-zero logical bank by handle. It does not charge a physical allocator or a bulk clear. Loading an input game, mask or table by reference does not copy its contents. One implementation convention is a pool of disjoint zero-default address ranges. The abstract store operation changes one cell without copying the bank. Host evaluation of Lean functions need not achieve these costs.
* [IndexedWidth.fits](../ATL/Complexity/IndexedWidth.lean) puts the inclusive bound on checked operands below 2 raised to twice the binary index width of k+q+p+m+ℓ+16. The fuel, trace meter and legality proofs are external. The local finite-port simulation does not constitute a compiler for all controller actions down to a single physical memory.

The distinction matters for reuse. Port bindings, garbage outside live cells and the lack of a cost for physical reservation belong to the indexed model. A separate low-level refinement may implement the allocator and handle stack or measure generated code. Such a refinement must not quote the weighted bound as a native runtime guarantee.

## Input and preparation

[ActiveInput.Represents](../ATL/Complexity/ActiveInput.lean) checks a header, explicit successors, the ordered pairs of active players and radices, labels and program cells. Omitted menus have size one. This layout preserves the profile order because a radix-one coordinate has only digit zero. The game index is independent of the formula. [ActiveAnswer.available](../ATL/Complexity/ActiveAnswer.lean) constructs it once for all queries. [ActiveSize.capacity](../ATL/Complexity/ActiveSize.lean) bounds game data by 6m+qp words under its stated accounting. The count excludes global headers, formula storage and scratch. At fixed p this is linear in m.

Both presentations begin with explicit successor arrays in joint-profile order. The Lean expression `(dense x).targets` specifies their contents by enumeration from the semantic game. It is not a request to tabulate a transition oracle during a query. Similarly, `ActiveInput.Represents` describes well-formed data. Its proof and the proof that a presentation exists do not run as part of the controller. Malformed strings belong to the separate validation theorem.

The active machine has no field for dense menus or nested labels. [ActiveReplay.step](../ATL/Complexity/ActiveReplay.lean) identifies each transition with the earlier schedule. Legality witnesses in Prop are erased. The external query clock allows 477mℓ live steps. For a common price ceiling H the proof gives a weighted bound of 479H mℓ, including the two extra charges. These constants depend on the program and counting convention.

Let k be the player count, p the proposition count and t the number of strategic occurrences. [DenseBound.solve](../ATL/Complexity/DenseBound.lean) bounds the dense execution by

$$
q(5p+3)+2 + 5ℓ+(4k+2)t+2 + 4qk+485mℓ.
$$

This is O(mℓ+qk+qp+kt). Since q ≤ m, t ≤ ℓ and m,ℓ ≥ 1, fixed k and p give O(mℓ). No preparation cost disappears by renaming the input. [DenseAlphabet.exceeds](../ATL/Complexity/DenseAlphabet.lean) gives a one-player family with arbitrary positive m and ℓ where converting all declared labels alone exceeds any proposed signature-independent multiple of mℓ. [MenuSeparation](../ATL/Complexity/MenuSeparation.lean) and [TreeSeparation](../ATL/Complexity/TreeSeparation.lean) isolate analogous costs of a dense scan and mask copying. These are limits on particular strategies for supplying the indexed representation.

## Status

MC-005 uses the [indexed operation contract](model-checking-plan.md#two-statements-to-prove-independently) adopted before this proof. Both the dense bounded-signature and indexed variable-signature versions now have uniform constants, with an explicit general setup bound. The [binary decision](explicit-completeness.md), the [native conversion experiment](label-addressing.md#native-access-experiment) and an eventual refinement of the allocator have different cost models.
