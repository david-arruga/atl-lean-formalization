# P-completeness of explicit ATL model checking

[Catalogue](../THEOREM_CATALOGUE.md#explicit-completeness) · [Verification](../PROGRESS.md#explicit-completeness-checkpoint) · [Machine conventions](machine-choice.md#common-machine-interface)

## The single language

[ExplicitComplete.complete](../ATL/Complexity/ExplicitComplete.lean) gives both membership in P and hardness for P under deterministic logarithmic-space many-one reductions. A word belongs exactly when it is the canonical encoding of a pointed game and formula, and that formula holds at the given state. The definition quantifies over the decoded instance. The equality proved in **same** identifies this set of words with the Boolean acceptance language used in [ChallengeBlock.hard](../ATL/Complexity/ChallengeBlock.lean).

The input has positive player, state and atom counts, positive local menus, explicit labels and one successor per joint move. Formula syntax uses atoms, negation, disjunction, strategic X, G and strong U. Coalition masks may include none or all of the players. All six constructors can nest arbitrarily. Truth uses the project's pure strategies on state histories with perfect information and recall. See the [scope](../SCOPE.md) and [word format](binary-games.md).

[AHK02, Theorem 5.2](../BIBLIOGRAPHY.md#ahk02) gives the classification and a finer transition-based bound. [LMO08, §3.1, Theorem 3.1](../BIBLIOGRAPHY.md#lmo08) specifies explicit concurrent games. Our classification fixes a binary encoding and concrete machines. The membership proof follows bounded iteration. The separate [sparse construction](sparse-regions.md) addresses the finer bound.

## From two frames to strong until

Reverse execution presents the guard A above the target B, followed by any older reports. The [previous loop](region-decision.md#temporal-iteration) needs both frozen bits at each of q addresses and the mutable seed B. A physical implementation must also handle equal child vectors, so searching for a distinguishing value cannot locate the frame boundary.

1. [TargetFrame](../ATL/Complexity/TargetFrame.lean) crosses the guard and one separator. The first target bit lies precisely at the future top of the contracted stack. This address depends on the tail length and q, independent of both operands.
2. [TargetSave](../ATL/Complexity/TargetSave.lean) copies only B's q bits onto a blank component at their current addresses. It leaves the entire active stack and input marks intact.
3. [GuardProjection](../ATL/Complexity/GuardProjection.lean) contracts the active pair by the left projection. The old guard now lies alongside the saved target. The pair walk also erases the vacated frame. The target copy survives every tick.
4. [UntilPrepare](../ATL/Complexity/UntilPrepare.lean) writes the saved target back to the active frame and stores the guard, target and fresh flag together. The resulting tape is exactly the required loop input. The guard may be false at a state already in B.

The guard and target lift to the recurrence B ∪ (A ∩ CPre(Z)), starting at B. The [until handler](../ATL/Complexity/UntilMachine.lean) executes q rounds, clears temporary data and returns to the opcode. G starts from the full region with empty target. X uses a single simultaneous predecessor sweep. The q-round choice follows finite convergence and works even when the sequence stabilizes early.

## First halt on arbitrary words

The upper bound uses a single deterministic tape with one head. Logical components share every head movement. The finite control and alphabet are independent of input length. The diagnostic type checks 7,504 control states and 5,396,586,696 work symbols. These large constants come from product alphabets. The implementation is intended to witness uniformity.

| Operation | Verified ticks for N input bits |
|---|---|
| Convert raw input and return | 2N+2 |
| Prepare both U operands | ≤ 12(N+2)² |
| Strong U including preparation | ≤ 112(N+2)⁵ |
| Any instruction including dispatch | ≤ 113(N+2)⁵ |
| First halt on the complete word | ≤ 163434(N+2)⁶ |

[FullBoot](../ATL/Complexity/FullBoot.lean) converts the original tape directly. [FullDecision.total](../ATL/Complexity/FullDecision.lean) rejects invalid inputs at validation, including the empty word. On valid words it builds the row and opcode indices. [FullDriver](../ATL/Complexity/FullDriver.lean) proves reverse traversal with the node bound on stack depth. [FullDispatch](../ATL/Complexity/FullDispatch.lean) uses two restoring tests for U and G before the Boolean and X control. Execution leaves exactly the root vector. Readout returns its bit at the original start state. The theorem **decides** relates that first halt directly to satisfaction. **membership** absorbs the constant into the polynomial allowed by the [decision model](../ATL/Complexity/Decision.lean).

## Lower bound and strength

The existing [log-space writer](transducers.md#complete-reduction) maps any language in the repository's P to well-formed instances with a fixed reachability formula on two-player turn-based games. Its second hardness conclusion already has the full language as codomain. **ExplicitComplete.reduction** packages the reducing function, the semantic equivalence and the bounded first halt on the resulting word. Its time bound is in the length of the produced word.

The separate restriction in [ClaimGame.FixedLanguage](../ATL/Complexity/ClaimSpace.lean) includes a turn-based test and an exact formula test. This checkpoint does not infer a complexity upper bound for checking those extra predicates by applying the unrestricted decider to arbitrary words. The fixed-query hardness result remains available independently.
