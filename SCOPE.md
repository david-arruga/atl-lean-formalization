# Scope and mathematical conventions

The baseline is the finite synchronous concurrent game structure (CGS) of [AHK02 §§2.1, 3.1–3.2](BIBLIOGRAPHY.md#ahk02). Generalizations in the Lean library are useful whenever their specialization recovers this baseline. [Catalogue](THEOREM_CATALOGUE.md) · [Architecture](ARCHITECTURE.md)

## Core

- There is at least one player. At each state each player has a nonempty finite action menu. A simultaneous full profile determines exactly one next state. A pointed game has an initial state. The generic mathematical type also admits infinite spaces.
- A coalition is a subset of the players. Both the empty and the grand coalition are legal. Strategies are pure and observe nonempty histories of states with perfect information and perfect recall. All compatible infinite plays count. Distinct actions may lead to the same observation.
- A formula uses atoms, negation, disjunction and coalitional X, G and strong U. Each strategic modality introduces its own strategy. G includes the present. In P U Q a play may reach Q immediately. P is required strictly before the chosen time. The same strategy must work for all plays, while the time may depend on the play.
- Boolean operations and F are derived. Truth and falsity currently use a designated atom. A literal atom-free language with primitive constants requires an explicit translation.
- Derivability is theoremhood in the premise-free Hilbert system. Finite completeness for individual formulas, completeness under arbitrary premises and compactness are different claims. The current finite-table theorem requires a nonempty player signature and an atom.

## Reading different uses of “ATL”

| Source convention | Treatment |
|---|---|
| AHK02 original grammar, also called ATLorig in LMO08 | Reference language. |
| Strategic release R | A path objective and an expressiveness boundary. Dual R is definable in the core. Strategic R and dual strong U each have an undefinable instance on concurrent games. |
| LMO08 and GV14 syntax allowing R | Record the source language. For transfer to the smaller grammar check the constructors used on both sides of any completeness proof. |
| CTL, coalition logic, modal K and alternation-free alternating μ-calculus | Include the comparisons and dependencies needed for ATL results. |
| Original ATL evaluated on alternative game representations | Include the semantic comparisons and representation-specific decision problems. Give every complexity result its encoding. |
| ATL*, ATL+, fairness constraints, imperfect information, asynchronous and resource variants | Record boundary statements where they clarify an ATL theorem. Full independent formalizations are outside the current mandate. |

## Agent conventions for satisfiability

Let supp(φ) be the players occurring in coalition annotations. A bit position in an ambient vector can exist even if no annotation sets it. Fix the vocabulary used to compute support before expanding abbreviations such as a grand coalition.

| Problem | Agent domain | Reference |
|---|---|---|
| Fixed | One nonempty finite signature shared by all inputs | [GvD06 Thm. 52](BIBLIOGRAPHY.md#gvd06) |
| Supplied | The instance contains a finite signature and a formula over it | [WLWW06 §3(i)](BIBLIOGRAPHY.md#wlww06) |
| General | Some admissible finite signature containing the support | [WLWW06 §3(ii)](BIBLIOGRAPHY.md#wlww06) and [GS09 Def. 2.23](BIBLIOGRAPHY.md#gs09) |
| Tight | Exactly the support | [WLWW06 §3(iii)](BIBLIOGRAPHY.md#wlww06) and [GS09 Def. 2.22](BIBLIOGRAPHY.md#gs09) |
| Loose, in the terminology following GS09 Cor. 2.25 | The support plus one fresh agent | [GS09 §2.4](BIBLIOGRAPHY.md#gs09) |

**Boundary case.** If the support is empty, the tight carrier conflicts with the positive-player requirement. The [word languages](docs/binary-formulas.md#five-decisions-on-words) reject empty support for positive tight instances. For general inputs the writer adds one player to the namespace. With empty support any positive carrier gives the same answer. The empty coalition remains legal for every positive carrier. The [agreement theorem](ATL/Satisfiability/Agreement.lean) proves the exact condition for a finite table. The [support theorems](ATL/Satisfiability/Support.lean) establish the positive-player convention on typed inputs, including the empty-support case.

With nonempty support, the formula ¬⟨⟨{a}⟩⟩X p ∧ ¬⟨⟨{a}⟩⟩X ¬p separates two conventions. With a as sole agent, choosing a full profile forces one of the two outcomes. With an extra agent who controls the truth of p at the next state, a can force neither. The [checked example](ATL/Examples/PlayerSupport.lean) follows [GS09 §2.4](BIBLIOGRAPHY.md#gs09).

## Complexity conventions

Model checking takes an explicitly described finite game, a formula and a designated state, or returns the whole truth region when specified. For AHK02, m counts full transition entries with multiplicity and ℓ measures the formula. The source discusses game size for a fixed alphabet of propositions. A theorem using indexed unit-cost operations must state its access assumptions. A uniform theorem on bit strings must also specify players, atomic indices, labels, menu sizes, transition addresses, formula representation and ill-formed inputs.

Use log-space many-one reductions for P-hardness and polynomial-time many-one reductions for EXPTIME-hardness. Record any different source convention. Separate correctness, event counts, time on encoded inputs, hardness and the fine O(mℓ) implementation bound. Their dependencies are listed under [model checking](THEOREM_CATALOGUE.md#model-checking) and [satisfiability](THEOREM_CATALOGUE.md#satisfiability-validity-and-reductions).
