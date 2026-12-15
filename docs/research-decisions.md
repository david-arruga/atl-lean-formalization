# Why these proofs are in the library

[Current checkpoint](../ESTADO.md) · [Theorem catalogue](../THEOREM_CATALOGUE.md) · [Verification history](../PROGRESS.md)

This record explains the mathematical purpose of the implementation choices. The catalogue tracks the status of the statements. The verification history records which checks ran. Revisit an entry when an assumption changes or a proved implication makes a second route unnecessary.

## Explicit model checking

The targets come from [AHK02, Theorem 5.2](../BIBLIOGRAPHY.md#ahk02) and [LMO08, Theorem 3.1](../BIBLIOGRAPHY.md#lmo08). AHK gives a linear-in-transitions treatment of individual strategic objectives via game algorithms. The project makes two upper-bound questions explicit because the representation and the charged operations differ.

| Target | Question | What would settle it here? |
|---|---|---|
| MC-005 | Can all formula regions be computed in $O(mℓ)$ indexed operations? | Bound setup, indexing and each strategic objective, with the input and access assumptions stated. |
| MC-006 | Is the explicit binary decision language in P? | One finite deterministic decision machine must halt with the correct answer on every word within a uniform polynomial time bound. |
| MC-007 | Does hardness survive fixing the formula and restricting the game? | A log-space many-one reduction whose range has both restrictions. [Proved](transducers.md#complete-reduction). |
| MC-008 | Is the same encoded problem P-complete? | Combine membership and hardness for exactly the same language. |

### Why use a direct lower bound?

**Decision, through block 66.** Start from the polynomial-time decider in the definition of P. A two-player game challenges local claims about its computation. This avoids having to import a complete formal proof of hardness for alternating graph accessibility and then reconcile its terminal-vertex conventions with total game tables.

**Evidence and reuse.** [The writer](../ATL/Complexity/ChallengeBlock.lean) maps every input to a valid explicit instance and preserves both answers. The word language, local tape recurrence and fixed-query specification can be used independently. The [alternative graph and circuit routes](../THEOREM_CATALOGUE.md#model-checking) retain their own proof obligations. The hardness result supplies no decision-time bound.

### Why keep the slower evaluator?

**Decision, blocks 67–89.** Use the finite fixed-point theorem to bound the number of rounds by the number of states. This gives a simple reference semantics for the stack program. A polynomial simulation may use sequential scans, which makes the addresses and storage costs explicit without assuming constant-time indexed memory.

**What it bought.** [FlatEval.correct](../ATL/Encoding/FlatEval.lean) covers even malformed inputs. The validation and mixed-radix addressing proofs apply before choosing an objective solver. Truth vectors and the original model checker provide a comparison point for future optimized implementations. The [event counts](word-evaluation.md) identify which loops a time proof must pay for.

**Why stop short of MC-005?** The [self-loop family](../checks/SweepSeparation.lean) gives exactly $q^2$ probes with $m=q$ and a fixed two-node formula. No constant times $mℓ$ pays for these probes. AHK's argument uses a different way of solving the strategic objectives. The [indexed worklist plan](model-checking-plan.md) aims to charge each transition a bounded number of times per occurrence. Its preparation and whole-formula costs remain to be verified.

**When to reconsider.** If the indexed algorithm acquires a polynomial simulation on the same word machine, that proof could also supply MC-006. There is no mathematical requirement to finish two separate machine simulations. Preserve the reference evaluator for correctness comparisons regardless of which route proves membership first.

### Why build an actual decision-tape prefix?

**Decision, blocks 90–113.** Start at the first unimplemented operation on arbitrary input. An event such as reading an index hides the work of finding its width, validating its value and moving the head. [The prefix machine](decision-prefix.md) performs these operations with a fixed control and charges actual ticks. The hardness transducer has separate input and work heads and a write-only output. Reusing its timing claims here would require a simulation.

**What it bought.** The next routine can assume three positive sizes and an in-range start state. The original word is still available. The head is on the first row or the blank if the suffix is empty. The continuation must reject invalid rows and formulas. [RowHandoff.polynomial](../ATL/Complexity/RowHandoff.lean) isolates that remaining obligation on the original decision model. The same linkage and traversal lemmas can support later mask and menu scans.

**Why mark and restore?** A one-way skip would lose the boundary between the binary field and the label bits. Temporary work symbols retain the bit values while making that boundary visible. Repeating the width pass after comparison trades additional sweeps for a simple continuation contract. The quadratic prefix bound permits that trade for MC-006. It is not a proposed implementation of MC-005.

**When to reconsider.** The present continuation uses three work symbols. If the row implementation needs more, prove a time-preserving alphabet extension or encode the extra symbols on tape with an explicit cost. A new interface should retain the successful cursor position and account for rejection on arbitrary words.
