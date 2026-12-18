# Agreement and player support

[Scope](../SCOPE.md#agent-conventions-for-satisfiability) · [Theorem catalogue](../THEOREM_CATALOGUE.md#satisfiability-validity-and-reductions) · [Executable example](../README.md#which-players-can-the-model-use)

## Which decision is being made?

Fix an input formula f with k player positions and p atoms. Its explicit masks determine the coalitions in f.decode. For the supplied problem the player set is the entire carrier of size k, including any unused positions.

[Agreement](../ATL/Satisfiability/Agreement.lean) proves the following equivalence for every such f.

```lean
FiniteSatisfiable f.decode ↔ 0 < k ∧ TypeElimination.rejects f = false
```

The backward implication uses the [generic acceptance theorem](../ATL/Satisfiability/EliminationTruth.lean) and the [finite model property](../ATL/Completeness/FiniteModel.lean). Every formula contains an atom. [Formula.baseAtom](../ATL/Formula.lean) follows the first child to a leaf, so no additional atom needs to be supplied. The forward implication interprets the witnessing table as a model and reads off its positive player count.

For positive k and every base atom, the finite certificate procedure returns true exactly when the rejection flag is false. Changing the base cannot change this answer. If the flag is true, a checked Hilbert refutation exists, and conversely. This is an existence theorem for certificates. Elimination itself returns a Boolean.

For zero players the generic semantics still allows a one-state model in which an atom is true. No finite AHK table can have zero players. The conjunction above accounts for this difference even if p is positive.

## From names to players

[Formula.support](../ATL/Satisfiability/Support.lean) collects the names occurring in coalition annotations. A renaming sends an annotation to its direct image. It must be injective on the support. The images of names that never occur are irrelevant. A player outside the image of the support is an outsider.

- A tight witness uses a positive finite carrier with every player named.
- A general witness uses any positive finite carrier admitting the names.
- A strict extension has at least one outsider. The actual support determines whether a supplied positive carrier is tight or strict.

The [separating formula](../ATL/Examples/PlayerSupport.lean) is the conjunction of ¬⟨⟨{a}⟩⟩X p and ¬⟨⟨{a}⟩⟩X ¬p. On the tight carrier, pick any full move. Its unique successor either satisfies p or falsifies p. The sole player can choose that move. In the two-player table the outside player can instead choose either truth value after any fixed proposal by a. This statement quantifies over completions of a simultaneous proposal and does not give the outside player additional observations.

## Why one outsider suffices

The argument follows [GS09 §2.4, Theorem 2.24 and Corollary 2.25](../BIBLIOGRAPHY.md#gs09), with [WLWW06 §3](../BIBLIOGRAPHY.md#wlww06) as the related signature comparison. The following is the library's formulation for concurrent games.

Let i and j give the old and new representatives of names. Choose a map r from old players to new players. For each mentioned name a, the inverse image of j(a) must consist exactly of i(a). If there are old outsiders, send all of them to one new outsider. This is possible whenever the old carrier is tight or the new one has an outsider.

At state s each new player b chooses a tuple of actions, one for each old player mapped to b. An empty tuple gives a dummy player just one choice. The [bundled model](../ATL/Model/BundlePlayers.lean) reads off the component of each old player and uses the old transition. It keeps both the states and their labels.

For a coalition of whole groups, unpacking the strategy preserves exactly the state paths. At each step unpack the joint profile explaining that transition. Conversely, put the components of an explaining old profile into the corresponding new tuples. These operations preserve agreement with the strategy at the same observed history. Every old strategy for the inverse image coalition can be packed in this way. Thus every path objective is preserved, including the next-state test defining the controllable predecessor.

Induction on the formula now gives equality of the two truth regions. A subformula only mentions names from the original support. Hence the same r works at every modality. For the final finite satisfiability statement we invoke finite model existence on the target signature. This last step need not preserve the number of states or enumerate the product menu. The pointwise statement concerns the intermediate grouped model.

## Typed decision and complexity

[InputFormula.checkGeneral](../ATL/Satisfiability/General.lean) inserts a false bit at position zero of every coalition mask, shifts old positions by one, and accepts when elimination does not reject. For a namespace of width k this uses k+1 players. If some positions were unused, there may now be several outsiders. The strict-extension theorem makes all such choices equivalent. No witness game is constructed by this translation.

An empty namespace is a legal input for the general problem. One fresh player is enough. An empty support, even in a nonempty namespace, has no positive tight witness. This differs from a formula mentioning a legal empty coalition alongside nonempty ones.

The [tests](../Audit.lean) cover opposite answer polarities, nested modalities, the zero-player exception, the separating example and an empty namespace. [Tight](../ATL/Satisfiability/Tight.lean) computes an exact enumeration with a single list of mentioned players shared by all subformulas. [Binary formula inputs](binary-formulas.md) describes the word decisions and their semantic guarantees. [General satisfiability](machine-choice.md#general-satisfiability) is EXPTIME-complete. [Tight hardness](../ATL/Complexity/TightHard.lean) is proved. [Tight membership](machine-choice.md#tight-satisfiability) follows by validated global compression and the supplied solver.
