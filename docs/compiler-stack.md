# How many pending subtrees does the compiler need?

[Proof inventory](../THEOREM_CATALOGUE.md#compiler-stack) · [Verification](../PROGRESS.md#label-access-checkpoint) · [Compiler](formula-fetch.md)

## Result

For every input formula with N constructor occurrences, the pending list of [TreeBuilder](../ATL/Complexity/TreeBuilder.lean) contains at most ⌊(N+1)/2⌋ subtree handles after any number of ticks. For every positive N and any signature with an atom, a tree attains this bound. This is the exact worst case for the current left-first traversal. The measurement excludes the current decoded operation, its mask, the input tree itself and the evaluation stack used later.

## Upper bound

[TreeFrontier.pending](../ATL/Complexity/TreeFrontier.lean) extracts the list during dispatch, scalar stores and mask copying. At halt it is empty. Write d for the list length and R for the number of constructors in its subtrees, counting occurrences even if two subtrees are equal.

* Initially d+R = 1+N.
* Opening a subtree consumes its root. The remaining descendants enter the list in zero, one or two child handles. Thus R decreases by one and d increases by at most one.
* Scalar stores, mask copying and their returns leave the pending list unchanged.
* Every pending subtree contains at least one node, so d ≤ R by [TreeStream.depth](../ATL/Complexity/TreeStream.lean).

Consequently 2d ≤ d+R ≤ N+1. The proof uses the expanded list only to define the measure. The executable compiler never needs to compute R. The result holds during a mask copy as well as at instruction boundaries.

## Attainment

Let r = ⌊(N−1)/2⌋. Start with an atom for odd N and its negation for even N. Wrap the current tree r times as the left operand of a disjunction with the same atom on the right. Each wrapper adds two nodes. [TreeFrontierSharp.descend](../ATL/Complexity/TreeFrontierSharp.lean) proves that each descent takes five actual compiler ticks from dispatch to dispatch, including both scalar writes. At time 5r there are r deferred right operands plus the base tree. This equals ⌊(N+1)/2⌋. The cases N=1 and N=2 already attain the bound at entry.

[FrontierShapes](../checks/FrontierShapes.lean) compares measured peaks with a separate recurrence. A binary node keeps the right reference during the entire left traversal, so its peak is max(1+left, right). A unary node inherits its child's peak. A leaf requires one handle.

## Storage obligation

This gives the capacity required by the abstract list. A concrete stack still needs a representation of each handle, an implementation of push and pop, and a cost for allocating or supplying the cells. In particular a binary opening must remove or overwrite the parent before installing both children if it wants to stay within this capacity. A safe refinement should push the right child first so that the left child is popped first. Strong U provides a test of the operand order.
