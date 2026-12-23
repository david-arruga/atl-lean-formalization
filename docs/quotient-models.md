# Stable quotients

[Coverage candidate](coverage-review-5.md#quotients-of-finite-games) · [Lean construction](../ATL/Model/Quotient.lean) · [Check](../checks/Quotient.lean)

A partition is supplied by a map from states to blocks and a representative of
each block. Stability is not phrased as equality of action names. Instead,
states in one block must match every coalition move in both directions, and
their atomic labels must agree. The states may therefore have different
state-dependent action types.

The quotient inherits the representative's legal actions and projects each
successor to its block. `StablePartition.projection` proves that the original
state and its block are related by an alternating bisimulation. Consequently
every classical ATL formula is preserved and reflected. Formula truth in a
block is independent both of the original state used to read it and of the
chosen representative.

The separate fixed-coalition example remains the required negative test:
equal labels alone do not justify merging states with different strategic
powers. This construction assumes stability; it does not compute the coarsest
stable partition, prove minimality, or implement a refinement algorithm. The
proof does not require the carrier to be finite.
