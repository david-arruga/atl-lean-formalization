# ATL Lean Formalization

A Lean 4 library for the alternating-time temporal logic of Alur, Henzinger, and Kupferman. It defines ATL formulas and their satisfaction on concurrent game structures with a valuation. For classical finite CGSs, the library proves locality of X, the greatest-fixed-point characterization of G, and the least-fixed-point characterization of strong U. Each temporal operand may itself contain strategic modalities.

For a finite player signature and a designated atom, every syntactically consistent ATL formula holds at the root of a tree model. With at least one player, folding this tree yields a finite CGS satisfying the same formula. For a finite signature with at least one player and a designated atom, validity over all finite CGSs is equivalent to derivability in the Hilbert calculus.

Explicit ATL model checking is [P-complete](ATL/Complexity/ExplicitComplete.lean) for the [binary language](docs/explicit-completeness.md). One deterministic tape machine decides all six constructors, rejects malformed words and has a sextic first-halt bound. The [log-space reduction](docs/transducers.md#complete-reduction) gives hardness even for a fixed reachability formula on two-player turn-based games.

[**ATL model checking in O(mℓ) indexed time**](docs/ahk52.md) · [Lean theorem](ATL/Complexity/AHK52.lean) · [Executable evaluator](ATL/Complexity/ActiveAnswer.lean). Here m counts joint transitions with multiplicity and ℓ counts formula occurrences. The evaluator computes the full truth region using indexed word and handle operations. One constant covers arbitrary signatures with active menus and addressable masks. Starting from dense rows and syntax trees includes preparation for fixed signature bounds, with [explicit extra terms](ATL/Complexity/ModelCheckingDense.lean) for varying signatures.

A single [explicit predecessor query](ATL/Complexity/CPreLanguage.lean) admits nonuniform AC⁰ circuits for a supplied layout or an encoded header. The [comparison of game representations](docs/atl26-02.md#rep-005--ordered-guards) explains how the cost of a table entry affects translation to ordered Boolean guards.

[Guarded game translations](docs/atl26-03.md) give exact worst-case entry counts and matching growth bounds in the reverse direction, with the representation costs stated explicitly. For [alternating transition systems](docs/ats-predecessors.md), the library characterizes attainable successors and verifies short binary witnesses. [Listed ATS model checking](docs/atl27-01.md) gives reductions in both directions for one step and a SAT-based algorithm for full formulas. It preserves the outcomes of the expanding compiler. [Adaptive oracle computation](docs/atl27-02.md) is equivalent to sequential verification for the binary machine model. [Ordinary timed reductions](docs/atl27-03.md) prove NP-hardness for one-step predecessor and Δ₂ᴾ-hardness for listed ATS model checking. [The matching physical upper bounds](docs/atl27-04.md) give NP-completeness on valid one-step inputs and Δ₂ᴾ-completeness for total listed model checking. The latter covers the original grammar and a distinct binary convention for strategic Release. For [ordered guards on implicit CGSs](docs/atl27-05.md), the total one-step language is Σ₂ᴾ-complete and both total model-checking languages are Δ₃ᴾ-complete.

## Satisfiability and validity on finite CGSs

An independent [Büchi tree-automaton decision procedure](ATL/Satisfiability/TreeTime.lean) has a [single-exponential indexed bound](docs/atl26-02.md#why-the-bound-holds) on typed formulas for each fixed positive player count. The binary results below have their own machine proofs.

All five binary languages below are EXPTIME-complete under polynomial-time many-one reductions. Each proof includes a logarithmic-space reduction and a deterministic time bound on arbitrary binary words. Malformed inputs are rejected.

| Problem | Which players may the model use? | Lean theorem | Proof |
|---|---|---|---|
| Fixed SAT | A positive count fixed before the input is read | [FixedComplete.complete](ATL/Complexity/FixedComplete.lean) | [Signature guard](docs/machine-choice.md#fixed-player-satisfiability) |
| Supplied SAT | The positive count in the header, including unused positions | [SuppliedComplete.complete](ATL/Complexity/SuppliedComplete.lean) | [Direct reduction](docs/machine-choice.md#complete-supplied-sat-reduction) |
| Tight SAT | Exactly the players mentioned in masks. Empty support rejects | [TightComplete.complete](ATL/Complexity/TightComplete.lean) | [Global compression](docs/machine-choice.md#tight-satisfiability) |
| General SAT | All named players and possibly others. An empty namespace is allowed | [GeneralComplete.complete](ATL/Complexity/GeneralComplete.lean) | [Fresh player](docs/machine-choice.md#general-satisfiability) |
| Fixed validity | Every finite model with the fixed positive player count | [ValidComplete.complete](ATL/Complexity/ValidComplete.lean) | [Guarded complement](docs/machine-choice.md#finite-validity) |

With **one propositional variable**, [satisfiability remains EXPTIME-complete](ATL/Complexity/MarkerComplete.lean) for every fixed positive number of players. The [full ATL translation](ATL/Complexity/BlockEndpoint.lean) preserves satisfiability in both directions, including for intermediate coalitions. The [proof guide](docs/atl27-07.md) explains the separate polynomial writers. The [source comparison](docs/atl27-08.md) covers arbitrary action menus, literal implication and falsity, binary variable names and exact decoding.

For **tight flat satisfiability**, [X alone](ATL/Complexity/FlatComplete.lean), [flat original ATL and flat X,U,R](ATL/Complexity/FlatFragments.lean) are Σ₃ᴾ-complete with variable positive player counts. The [proof guide](docs/atl27-06.md) explains the finite witnesses and the separate one-letter CTL reduction.

The [supplied decision machine](ATL/Complexity/SATFullDecision.lean) halts within $2^{364(B+2)^2}$ transitions on $B$ bits. The [finite serial CTL lower bound](ATL/Complexity/SerialHardness.lean) uses Booleans, AX and AG. The finite CGS classifications and comparisons with other representations have distinct scopes.

The [core inventory](ROADMAP.md#core-checkpoint) contains 65 proved claims and five definitions. The [verification record](PROGRESS.md#tight-satisfiability-and-core-inventory) describes the checks and the remaining work outside the core.

The [mathematical coverage index](docs/coverage.md) links classical results to their Lean declarations and lists open decision and complexity results. The [December 2026 audit](docs/audit-2026-12-13.md) reviews the modules individually and includes reproducible checks of their assumptions.

[Mission](MISSION.md) · [Scope](SCOPE.md) · [Roadmap](ROADMAP.md) · [Theorem catalogue](THEOREM_CATALOGUE.md) · [Bibliography](BIBLIOGRAPHY.md) · [Architecture notes](ARCHITECTURE.md) · [Research decisions](docs/research-decisions.md) · [Review status](PROGRESS.md)

English is the official language of the project. Earlier documentation is being translated section by section.

| Topic | Definitions, theorems, and sources |
|---|---|
| Finite CGSs in AHK §2.1 | [Action table, transitions, valuation, and interpretation as a model](ATL/Model/FiniteCGS.lean) |
| Concurrent games | [Coalition moves and compatible successors](ATL/Game/Basic.lean) |
| Strategies, outcomes, and the locality of X | [Lean theorem](ATL/Game/Next.lean) · [Statement and correspondence with AHK §3.2](docs/semantica/localidad-de-X.md) |
| Syntax and satisfaction for atoms, ¬, ∨, X, G, and strong U | [Grammar](ATL/Formula.lean) · [Semantic clauses and basic theorems](ATL/Semantics.lean) · [AHK §§3.1–3.2](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=14) |
| Examples and counterexamples | [One-player switch](ATL/Examples/Switch.lean) · [Two simultaneous bit choices](ATL/Examples/MatchingBits.lean) |
| Fixed points for G and U | [Greatest fixed point for G](ATL/Game/Always.lean) · [Least fixed point for U, positional strategy, and deadline](ATL/Model/FiniteUntil.lean) · [Mathematical proofs](docs/semantica/puntos-fijos-G-U.md) |
| Executable finite predecessor | [One-step forcing and correctness of `FiniteCGS.cpreBool`](ATL/Model/FinitePredecessor.lean) · [Evaluation for all four coalitions in the bit game](ATL/Examples/MatchingBits.lean) |
| Reduction to a two-player turn-based game | [Preservation of F, G, and guarded U at original states](ATL/Game/MoveArena.lean) · [AHK Proposition 5.1](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=24) |
| Attractor adjacency lists and counters | [Edge multiplicities, fresh marks, and the universal predecessor test](ATL/Game/AttractorCounters.lean) |
| Reachability attractor | [Backward propagation and equivalence with coalition reachability](ATL/Game/Attractor.lean) |
| Indexed attractor worklist | [Counter-based reachability, exact queue balance, and linear event bounds](ATL/Game/IndexedWorklist.lean) · [Correctness on the numbered coalition arena](ATL/Model/NumberedArena.lean) · [Guarded strong until](ATL/Model/NumberedUntil.lean) |
| Size of the turn-based game | [At most 2m distinct vertices and 2m distinct edges for a table of m entries](ATL/Model/FiniteMoveArena.lean) |
| Finite evaluator cost | [Transition probes for X and for fixed-point rounds of G and U, compared with AHK §5.1](docs/semantica/coste-evaluador.md) |
| Decision tape | [Exact paths](ATL/Complexity/TickPath.lean) · [Prefix machine](ATL/Complexity/GamePrefix.lean) · [Complete row](ATL/Complexity/WideHandoff.lean) · [One-bit games](ATL/Complexity/SmallExact.lean) |
| Evaluation on arbitrary words | [Validation](ATL/Encoding/GameCost.lean) · [Stack program](ATL/Encoding/RegionStack.lean) · [Flat successor access](ATL/Encoding/FlatEval.lean) · [Cost model](docs/word-evaluation.md) |
| Fixed reachability query | [Turn-based game](ATL/Complexity/ClaimGame.lean) · [Truth of claims and the root formula](ATL/Complexity/ClaimTruth.lean) · [Numbered table and exact binary size](docs/claim-numbering.md) · [Complete log-space reduction](docs/transducers.md#complete-reduction) |
| Local computation | [Three-cell rule and head preservation](ATL/Complexity/Local.lean) · [Backward claims and acceptance](ATL/Complexity/CellClaim.lean) · [Circular simulation](ATL/Complexity/FiniteTape.lean) · [Clock bounds](ATL/Complexity/Clock.lean) |
| First claim | [Time-zero proposals](docs/transducers.md#first-claim) · [Prefix through ID 3](ATL/Complexity/FirstClaim.lean) |
| Absorbing rows | [Win and Lose](docs/transducers.md#absorbing-rows) · [Prefix up to claim ID 3](ATL/Complexity/SinkRows.lean) |
| Complete root row | [Complete root row](docs/transducers.md#complete-root-row) · [Uniform prefix map](ATL/Complexity/RootComplete.lean) · [Native experiment](checks/RootEmission.lean) |
| First successor | [Destination arithmetic](docs/transducers.md#first-successor-from-blank-tape) · [Lose](ATL/Complexity/RootTarget.lean) · [Both branches](ATL/Complexity/RootChoice.lean) |
| Index marker | [Preparing the index marker](docs/transducers.md#preparing-the-index-marker) · [Lean computation](ATL/Complexity/IndexMarker.lean) |
| Padded binary emission | [Padded binary emission](docs/transducers.md#padded-binary-emission) · [Lean scanner](ATL/Complexity/DigitScan.lean) · [Index proof](ATL/Complexity/PaddedIndex.lean) |
| Ordered root successors | [Ordered root successors](docs/transducers.md#ordered-root-successors) · [Lean specification](ATL/Complexity/RootSuccessors.lean) |
| Root row fields | [Root row fields](docs/transducers.md#root-row-fields) · [Lean writer](ATL/Complexity/RootRow.lean) |
| Binary root index | [Binary root index](docs/transducers.md#binary-root-index) · [Lean scanner](ATL/Complexity/RootIndex.lean) |
| State count | [State count](docs/transducers.md#state-count) · [Lean computation](ATL/Complexity/StateCount.lean) |
| Unary header output | [Unary header output](docs/transducers.md#unary-header-output) · [Lean emitter](ATL/Complexity/UnaryOutput.lean) |
| Fixed-word output | [Fixed-word output](docs/transducers.md#fixed-word-output) · [Lean emitter](ATL/Complexity/FixedOutput.lean) |
| Ordered challenge rows | [Ordered challenge rows](docs/claim-numbering.md#ordered-challenge-rows) · [Lean enumeration](ATL/Complexity/ChallengeRows.lean) |
| Ordered claim rows | [Ordered claim rows](docs/claim-numbering.md#ordered-claim-rows) · [Lean enumeration](ATL/Complexity/ClaimRows.lean) |
| Pair traversal | [Pair traversal](docs/transducers.md#pair-traversal) · [Lean loop](ATL/Complexity/PairTraversal.lean) · [Native check](checks/PairTraversal.lean) |
| Address boundary | [Address boundary](docs/transducers.md#address-boundary) · [Lean control](ATL/Complexity/AddressBoundary.lean) |
| Time boundary | [Time boundary](docs/transducers.md#time-boundary) · [Lean comparison](ATL/Complexity/TimeBoundary.lean) |
| Claim counter advances | [Claim counter advances](docs/transducers.md#claim-counter-advances) · [Lean control](ATL/Complexity/ClaimAdvance.lean) |
| Initial claim counters | [Initial claim counters](docs/transducers.md#initial-claim-counters) · [Lean initialization](ATL/Complexity/ClaimInit.lean) |
| Claim address | [Claim address](docs/transducers.md#claim-address) · [Lean control](ATL/Complexity/ClaimAddress.lean) |
| Probe dispatch | [Probe dispatch](docs/transducers.md#probe-dispatch) · [Lean control](ATL/Complexity/ProbeDispatch.lean) |
| Input lookup | [Indexed input lookup](docs/transducers.md#indexed-input-lookup) · [Lean lookup](ATL/Complexity/InputLookup.lean) |
| Polynomial clock | [Polynomial clock base](docs/transducers.md#polynomial-clock-base) · [Lean scan](ATL/Complexity/ClockBase.lean) · [Fixed power](docs/transducers.md#fixed-power) · [Lean power](ATL/Complexity/ClockPower.lean) · [Game deadline](docs/transducers.md#game-deadline) · [Lean deadline](ATL/Complexity/ClockRound.lean) |
| Multiplication | [Multiplication and accumulation](docs/transducers.md#multiplication-and-accumulation) · [Lean routines](ATL/Complexity/Multiply.lean) |
| Addition and copying | [Source-preserving addition and copying](docs/transducers.md#source-preserving-addition-and-copying) · [Lean routines](ATL/Complexity/PreservingAdd.lean) |
| Counted transfer | [Counted register transfer](docs/transducers.md#counted-register-transfer) · [Lean routines](ATL/Complexity/Transfer.lean) |
| Decrement | [Decrement with borrow](docs/transducers.md#decrement-with-borrow) · [Lean routines](ATL/Complexity/Decrement.lean) |
| Terminating iteration | [Terminating register loops](docs/transducers.md#terminating-register-loops) · [Lean routines](ATL/Complexity/RegisterLoop.lean) |
| Conditional operations | [Conditional register operations](docs/transducers.md#conditional-register-operations) · [Lean routines](ATL/Complexity/RegisterBranch.lean) |
| Register access | [Fixed-distance register calls](docs/transducers.md#fixed-distance-register-calls) · [Lean routines](ATL/Complexity/RegisterAccess.lean) |
| Register movement | [Two-way register navigation](docs/transducers.md#two-way-register-navigation) · [Lean routines](ATL/Complexity/RegisterMove.lean) |
| Adjacent registers | [Adjacent registers](docs/transducers.md#adjacent-registers) · [Lean construction](ATL/Complexity/Adjacent.lean) |
| Dynamic allocation | [Dynamic scratch allocation](docs/transducers.md#dynamic-scratch-allocation) · [Lean loop](ATL/Complexity/ScratchLoop.lean) |
| Scratch padding | [Scratch marker and padding](docs/transducers.md#scratch-marker-and-padding) · [Lean block writer](ATL/Complexity/ScratchBlock.lean) |
| Register navigation | [Length continuation and navigation](docs/transducers.md#continuation-and-navigation) · [Lean composition](ATL/Complexity/LengthNavigation.lean) |
| Length computation | [Input length](docs/transducers.md#input-length-from-blank-tape) · [Lean machine and bound](ATL/Complexity/LengthRegister.lean) |
| Register composition | [Register control](docs/transducers.md#register-control) · [Lean control simulation](ATL/Complexity/CounterControl.lean) |
| Binary registers | [Work-tape counters](docs/transducers.md#binary-registers) · [Lean routines](ATL/Complexity/BinaryCounter.lean) |
| Sequential game output | [Emission order and proof boundary](docs/claim-numbering.md#sequential-emission) · [Single-symbol access](ATL/Complexity/ClaimAccess.lean) · [Counter widths](ATL/Complexity/ClaimCounters.lean) |
| Logarithmic work space | [Transducer model and bounds](docs/transducers.md) · [Identity writer](ATL/Complexity/Copy.lean) · [Conditional hardness proof](ATL/Complexity/ClaimSpace.lean) |
| Deterministic time | [Machine semantics](ATL/Complexity/Machine.lean) · [P, EXPTIME and complement closure](ATL/Complexity/Decision.lean) · [Assumptions and next proof](docs/machine-choice.md#common-machine-interface) |
| Binary formulas | [Format and worked example](docs/binary-formulas.md) · [Round trips](ATL/Encoding/FormulaInput.lean) · [Decisions on words](ATL/Encoding/FormulaLanguages.lean) |
| Finite satisfiability | [Terminating decision, model and refutation certificates](ATL/Satisfiability/Decision.lean) |
| Satisfiability by type elimination | [Executable rejection test](ATL/Satisfiability/Elimination.lean) and [truth in the finite scheduled model](ATL/Satisfiability/EliminationTruth.lean) |
| Agreement of the two decisions | [Finite table criterion, Boolean polarity and independently checked refutations](ATL/Satisfiability/Agreement.lean) |
| Named and outside players | [Regrouping actions](ATL/Model/BundlePlayers.lean) · [Support and renaming](ATL/Satisfiability/Support.lean) · [General satisfiability](ATL/Satisfiability/General.lean) · [Separation](ATL/Examples/PlayerSupport.lean) |
| Executable model checking for finite ATL | [`FiniteCGS.check_correct` for all six constructors](ATL/Model/FiniteCheck.lean) |
| Evaluation by regions | [Correctness for nested formulas and the q-round bound on q states](ATL/Model/FiniteRegions.lean) · [AHK Figure 3](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=20) |
| Co-strategies | [Proposals and joint plays](ATL/Game/CoStrategy.lean) · [Dual fixed points for failed G and U](ATL/Game/CoStrategyDuality.lean) · [Source comparison](docs/co-strategies.md) |
| Perfect-recall and positional strategies | [Equality of truth sets for all ATL formulas on finite states](ATL/Model/Positional.lean) · [Image-finite extension](ATL/Model/ImageFinitePositional.lean) · [Nested X and G example](ATL/Examples/MatchingBits.lean) |
| Alternating bisimulation | [Coalitional definition and invariance for ATL](ATL/Model/Bisimulation.lean) · [Two implementations of the switch](ATL/Examples/Switch.lean) |
| Hennessy–Milner characterization | [Logical equivalence, alternating bisimulation, and separating formulas with X](ATL/Model/HennessyMilner.lean) |
| Depth of a separating formula | [Bisimulation rounds and a finite bound](ATL/Model/BisimulationDepth.lean) · [A family with exact minimum depth](ATL/Examples/Countdown.lean) |
| CTL and ATL | [Path semantics and the embedding of CTL](ATL/CTL/Embedding.lean) · [Equivalence for one player and separation for two](ATL/CTL/Expressiveness.lean) |
| Synchronous turn-based games | [AHK's criterion on finite tables](ATL/Model/FiniteTurnBased.lean) · [Duality for X and for reachability versus safety](ATL/Game/TurnBased.lean) · [Railway controller](ATL/Examples/Railway.lean) |
| Until and release | [Path objective, greatest fixed point, positional strategy, and turn-based duality](ATL/Game/Release.lean) · [Concurrent counterexample](ATL/Examples/MatchingBits.lean) · [Two kinds of plays under one strategy](ATL/Examples/Release.lean) |
| Release separation (LMO Theorem 4.3) | [Figure 6, both players’ move tables, and separation by release at every level](ATL/Expressiveness/ReleaseFamily.lean) · [Agreement by formula size and non-definability in classical ATL over the family](ATL/Expressiveness/ReleaseAgreement.lean) |
| Coalition laws and reachable states | [One-step laws](ATL/Game/Coalition.lean) · [Universal modality and local principles](ATL/Game/Reachability.lean) · [Connection with the deductive calculus](docs/semantica/leyes-de-coaliciones.md) |
| Goranko–van Drimmelen calculus | [Axiom schemata and rules](ATL/Deduction/Calculus.lean) · [Soundness over finite CGSs](ATL/Deduction/Soundness.lean) · [Ten derived laws and rules (Proposition 28)](ATL/Deduction/Derived.lean) |
| Preliminaries to completeness | [Syntactic consistency, reduction to finite model existence, and Lemma 31](ATL/Deduction/Consistency.lean) |
| Normal form and closures | [Derivable equivalence (Proposition 30)](ATL/Completeness/NormalForm.lean) · [Least closure](ATL/Completeness/Closure.lean) · [Finiteness of the extended closure](ATL/Completeness/ExtendedClosure.lean) |
| Model labels | [Eventuality fulfillment and successor conditions at a node](ATL/Completeness/LocalConditions.lean) |
| Consistent one-step tree | [Existence from a root label (Lemma 33)](ATL/Completeness/LocalTree.lean) · [Consistency of child labels](ATL/Completeness/Successors.lean) · [Profiles and branching degree](ATL/Completeness/MoveTable.lean) |
| Maximal labels and Lemma 35 | [Consistent extension and finiteness of Γ](ATL/Completeness/MaximalLabels.lean) · [Characteristic formula for every subset of Γ](ATL/Completeness/Characteristic.lean) |
| Realization in finite trees | [Strategies, co-strategies, and the four realization conditions (Definition 34)](ATL/Completeness/Realization.lean) · [Realizing positive U and negated G; model components (§§4.4–4.5)](ATL/Completeness/Eventualities.lean) |
| Final tree and completeness | [Assembly in rounds](ATL/Completeness/FinalTree.lean) · [Realization at every node (Lemmas 41–42)](ATL/Completeness/GlobalRealization.lean) · [Interpreting the tree as a game](ATL/Completeness/TreeModel.lean) · [Truth lemma and model existence (Lemma 43 and Theorem 44)](ATL/Completeness/Truth.lean) |
| Finite model property and finite completeness | [Folding the tree by phase and component](ATL/Completeness/FiniteComponents.lean) · [Truth preservation under perfect-recall strategies](ATL/Model/Transfer.lean) · [Theorem 46 and finite countermodels](ATL/Completeness/FiniteModel.lean) |

In the simultaneous bit game, can a coalition reach a state where the bits will agree forever? Run the following in a Lean file in the project. Each list gives the answers at states 0 through 4.

```lean
import ATL.Examples.MatchingBits
open ATL.Examples.MatchingBits
#eval permanentMatchAnswers (fun _ => True)       -- [true, true, false, false, true]
#eval permanentMatchAnswers (fun a => a = 0)      -- [false, true, false, false, true]
```

## Which players can the model use?

Consider a player who cannot force p at the next state and cannot force its negation either. This is impossible if that player chooses the entire action profile. An outsider who controls the next bit makes it possible. The [example](ATL/Examples/PlayerSupport.lean) proves both statements.

```lean
import ATL
open ATL
#eval
  let p : InputFormula 1 1 := .atom 0
  let yes := InputFormula.next #v[true] p
  let no := InputFormula.next #v[true] (.neg p)
  let f := InputFormula.neg (.disj yes no)
  (!TypeElimination.rejects f, f.checkGeneral)  -- (false, true)
```

The first answer uses exactly the supplied player set. The second allows extra players. [Agreement and player support](docs/player-support.md) explains why one fresh player suffices and how a zero-width namespace differs from a zero-player game.

## Reading a binary input

A formula word contains two unary headers followed by a prefix tree. The following atom is satisfiable under the supplied one-player signature. It is not valid. It names no players in coalition annotations, so it has no positive tight carrier. General satisfiability permits an outsider.

```lean
import ATL
open ATL.Encoding

#eval
  let w := encodeFormula ⟨1, 1, .atom 0⟩
  (w.length, suppliedSAT w, fixedValid 1 w, tightSAT w, generalSAT w)
  -- (8, true, false, false, true)
```

[Binary formula inputs](docs/binary-formulas.md) gives the bit layout, the exact length and the five decision predicates. The library proves canonical decoding and rejection of malformed inputs. It also proves length bounds on the signature transformations. [Explicit pointed games](docs/binary-games.md) now have a verified encoding, exact size and model-checking decision. The [general signature conversion](ATL/Complexity/FreshClock.lean) has a quartic budget. [Exact support compression](ATL/Complexity/ExactClock.lean) has a quadratic budget after validation and indexing.

## Foundations and derived operators

The library follows [AHK §§3.1–3.2](https://www.cis.upenn.edu/~alur/Jacm02.pdf). The six primitive constructions are atoms, negation, disjunction and the strategic modalities X, G and strong U. Section 3.4 relates the original language to ATL*. This project focuses on classical ATL.

| Construction | Verified meaning | Lean declarations |
|---|---|---|
| Conjunction, implication and equivalence | Their usual truth conditions hold at the current state. | `Model.satisfies_conj`, `Model.satisfies_imp`, `Model.satisfies_equiv` |
| Truth and falsity | Given any base atom p, truth holds everywhere and falsity nowhere. | `Model.satisfies_truth`, `Model.not_satisfies_falsity` |
| ⟨⟨A⟩⟩Fφ | One strategy of A ensures that every compatible play reaches φ, possibly at time zero. The time may depend on the play. | `Model.satisfies_eventually_iff` |
| Universal modality ⟨⟨∅⟩⟩Gφ | φ holds at every reachable state, including the root. | `Formula.everywhere`, `Model.satisfies_empty_always_iff_reachable` |
| Strategic duals for X, G, F and the release objective | For every strategy of A there is a compatible play satisfying the objective. | `Model.satisfies_dualNext`, `satisfies_dualAlways`, `satisfies_dualEventually`, `satisfies_dualRelease` (in `ATL.Model`) |
| Path quantifiers E and A | E is the grand coalition's guarantee. A is its dual and also the empty coalition's guarantee. | `Model.enforces_iff_pathQuantifier`, `Model.unavoidable_grand_iff` |
| Uniform substitution | Interpret each atom by the truth of its replacement. This gives the truth of the substituted formula and preserves finite validity and derivability under the finite nonempty signature assumptions. | `Model.satisfies_subst`, `FiniteValid.subst`, `Derivable.uniform_subst` |
| Strategies on the unfolding | At a fixed root, the original outcomes are exactly the projections of outcomes for the corresponding positional tree strategy. Every positional tree strategy arises this way. | `Model.outcome_iff_exists_unfolding`, `Model.unfold_foldStrategy`, `Model.enforces_iff_positional_unfolding` |
| Tree of histories | Last-state projection is an alternating bisimulation. Each legal path lifts uniquely from any node with the required initial state. | `Model.unfolding_bisimulation`, `Model.unfolding_satisfies_iff`, `Model.unfolding_path_lift` |
| Generated submodel | The reachable states form the smallest domain containing the root and closed under all legal profiles. Inclusion preserves formula truth at each retained state. | `Game.reachable_closed`, `Game.reachable_le_of_closed`, `Model.generated_satisfies_iff` |
| Replacement in ATL contexts | Two formulas are interchangeable in every context at s exactly when they agree at every state reachable from s. | `Model.replacement_iff_reachable`, `Derivable.replace_equiv` |
| Full strategy profile | Fixing a strategy for a coalition and one for its complement determines a unique path from a root. Varying the latter yields precisely the outcomes of the former. | `Game.profile_outcome_unique`, `Game.outcome_iff_exists_profilePlay`, `Model.enforces_iff_all_opponent_strategies` |
| Dependent and uniform responses | The dual allows a response per proposed strategy. A single response against all strategies amounts to enforcement by the complement. Simultaneous bits separate the two. | `Model.unavoidable_iff_strategy_responses`, `Model.complement_enforces_iff_uniform_response`, `Examples.MatchingBits.response_order_gap` |
| Combining strategies | Disjoint coalitions can guarantee their path objectives together. Strategies agreeing on shared agents at every history can also be combined. | `Game.outcome_union_implies`, `Model.enforces_superadditive` |
| Coalition enlargement | A larger coalition retains every path objective the smaller one can enforce. | `Model.enforces_coalition_mono` |
| Legal histories | Restricting strategies to legal histories preserves outcomes and gives the same guarantees from each state. | `Game.legalOutcome_restrict_iff`, `Model.enforces_iff_legalStrategy` |

See [Formula](ATL/Formula.lean) for the connectives, [Semantics](ATL/Semantics.lean) for their truth conditions, [Reachability](ATL/Game/Reachability.lean) for the universal modality and [LegalHistory](ATL/Game/LegalHistory.lean) for the domain of strategies.

The dual notation ⟦A⟧ in AHK §3.2 keeps the same coalition A when negating a guarantee. The duals for X, G and F are abbreviations in the original grammar. We can also express ⟦A⟧(φ R ψ) as the negation of ⟨⟨A⟩⟩(¬φ U ¬ψ). Some instances of ⟦A⟧(φ U ψ) are inexpressible in this grammar even over finite CGSs. [Dual semantics](ATL/Model/StrategicDual.lean) · [Counterexample](ATL/Expressiveness/FiniteRelease.lean) · [LMO §4.2](https://lmcs.episciences.org/826/pdf#page=20)

A context may repeat its placeholder and combine it with fixed formulas. If φ and ψ differ at a reachable state, the context ⟨⟨∅⟩⟩G(placeholder ↔ φ) distinguishes the two substitutions at the root. When a switch is off, both “on” and ⊥ are false. Strategic X distinguishes them since the player can turn the switch on and can never make ⊥ true. [Criterion](ATL/Model/Replacement.lean) · [Example](ATL/Examples/Switch.lean)

In `M.generated r`, each state carries a proof of reachability from r. Legal actions, labels and successors are inherited. Inclusion satisfies both directions of alternating bisimulation. The argument applies to every domain closed under all profiles. [Construction and proofs](ATL/Model/Generated.lean)

The unfolding records histories of observed states. Profiles giving the same successor at one node lead to the same child. Revisiting a state creates a new node, so a finite CGS can have an infinite unfolding. Every ATL formula has the same truth value at a node and its last original state. [Unfolding](ATL/Model/Unfolding.lean) · [AHK §3.2](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=14)

A positional choice in the tree can distinguish two visits to the same original state. Starting with the switch off, a positional tree strategy can ensure “off at time 1 and on at time 2”. The original game requires distinguishing the two visits to the off state for this path objective. The correspondence holds from the root for every predicate on state sequences. [Strategy correspondence](ATL/Model/UnfoldingStrategy.lean) · [Verified example](ATL/Examples/Switch.lean)

Every joint outcome of compatible strategies follows each strategy separately. The converse holds if each observed transition identifies a unique complete profile. In the two-bit example, 00 and 11 can explain the same step even though the combined instructions require 01. [Strategy composition](ATL/Game/StrategyUnion.lean) · [Counterexample](ATL/Examples/MergedOutcomes.lean)

## Co-strategies and the order of choices

A co-strategy answers each possible coalition proposal. An ordinary strategy of the complementary coalition only sees the state history. If a coalition cannot maintain P, one co-strategy forces a violation of P on every compatible play. If the coalition cannot enforce P until Q, one co-strategy ensures that every occurrence of Q has a strictly earlier failure of P. A target at time zero rules this out. See the [definitions, fixed points and proofs](docs/co-strategies.md).

When every state has finitely many distinct successors, positional and perfect-recall truth agree for all original ATL formulas, even with infinitely many states. The [infinite-branching example](ATL/Examples/InfiniteBranching.lean) illustrates the difference between eventual success on each play and a single finite deadline for all plays.

The [three-state safety example](ATL/Examples/SafetyWitnesses.lean) shows why two separate G guarantees may require incompatible choices. A common strategy or an implication that holds on every reachable state suffices for [the corresponding inference](ATL/Game/Always.lean).

## A uniformly branching tree

Corollary 45 of Goranko and van Drimmelen fixes the shape of the tree before choosing the valuation. Let `n` count players and `L = f.nodeCount` count original syntax nodes including every negation. The verified construction uses `K = 4 * L * (1 + 2 * 2^n) + 1` actions per player. Each node has exactly `K^n` distinct children, one per full profile. For every satisfiable formula of this length there is a valuation making it true at the root. This is a sufficient bound. Its minimality remains open here. [Tree, bound and corollary](ATL/Completeness/Branching.lean) · [Duplicating actions](ATL/Model/ActionCopies.lean)

## Representing a game

A player is an element `a : Agent`. A coalition is a set of players given by membership `C : Agent → Prop`. At state `s`, agent `a` chooses an element of `Action s a`. A coalition move chooses for each member. A full profile chooses for every player and determines a unique successor through `next`. The valuation `label s p` states whether atom `p` holds at `s`.

For the finite definition in [AHK §2.1](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=6), use `FiniteCGS k q p` with k players, q states and p propositions. The fields require at least one player and at least one legal action for every state and player. The interpretation `toModel` preserves the transition table and valuation.

On a finite perfect-information CGS, `S.toModel.satisfiesPositional_eq f` relates two readings of every formula. In `Satisfies` the coalition chooses using the state history. In `SatisfiesPositional` it uses the current state. Each strategic operator chooses its own strategy and considers every compatible play. In the two-bit game both players together can produce a match in one step. The empty coalition can then ensure that the match persists because the resulting state is absorbing. [Positional semantics](ATL/Model/Positional.lean) · [AHK p. 690](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=19)

States over the same agents and atoms can offer different moves and satisfy the same formulas. Alternating bisimulation requires agreement on atoms. For every coalition move on the first side there must be a move on the second side whose every possible successor has a related successor allowed by the first move. The reverse condition must hold too. In the switch example, remembering the previous value and adding a redundant button in the on state preserves every formula over the “on” atom. [Definition and theorem](ATL/Model/Bisimulation.lean) · [Laroussinie, Markey and Oreiby, FoSSaCS 2007](https://www.irif.fr/~francoisl/PUBLIS/LMO-fossacs07.pdf#page=9)

When every state on both sides has finitely many distinct successors, ATL equivalence coincides with alternating bisimilarity. Atoms, negation, disjunction and nested strategic X suffice to distinguish any inequivalent pair. The separating formula can depend on the games and points. There may be infinitely many states overall and infinitely many actions with repeated effects. For states `Fin q`, use `Game.imageFinite_fin`. [Theorems and formula construction](ATL/Model/HennessyMilner.lean)

Round zero compares atoms. Each later round compares coalition moves in both directions using the previous round for successors. Under the finite-successor assumption, remaining related at round `d` amounts to agreement on every Boolean strategic-X formula of depth at most `d`. For games with `q` and `r` states, `q*r` rounds suffice since each strict round discards at least one pair. In the countdown family one game reaches the atom after `k` steps and the other stays where it is false. The minimum distinguishing X depth is exactly `k`. [Depth bound](ATL/Model/BisimulationDepth.lean) · [Countdown](ATL/Examples/Countdown.lean)

CTL uses the graph with an edge for every transition realized by some full profile. Its translation to ATL preserves truth regions, with A mapped to the empty coalition and E to the grand coalition. Each legal path can be the unique outcome of a strategy of the grand coalition, even with repeated states. Every serial labelled graph has a one-player realization. On one-player games ATL also translates to CTL. With two players, changing who controls a switch can alter ATL truth while preserving all CTL formulas on the graph. [Translations and separation](ATL/CTL/Expressiveness.lean) · [AHK pp. 674–675](https://www.cis.upenn.edu/~alur/Jacm02.pdf)

In a turn-based synchronous CGS, each state has a designated player and all others have exactly one legal action. A coalition containing the designated player can enforce a next-step objective iff some successor satisfies it. A coalition excluding that player needs every successor to satisfy it. The local argument allows redundant actions of other players when they never affect the successor. In a turn-based game the regions for forcing reachability and for opponents to maintain avoidance forever are complementary. [AHK §2.1.1 and Example 2.2](https://www.cis.upenn.edu/~alur/Jacm02.pdf#page=9) · [Lean proofs](ATL/Game/TurnBased.lean)

For the path objective `P R Q`, Q must hold through the first occurrence of P, including that instant. If P never occurs, Q must always hold. In turn-based games failure of C to enforce `P U Q` is equivalent to its complement enforcing `(¬P) R (¬Q)`. In simultaneous games the coalitions cannot both enforce these opposing objectives, yet both can fail, as in the two-bit game. The library interprets release on paths and translates strategic release into the original language on turn-based games. [Formalization](ATL/Game/Release.lean) · [LMO §4](https://lmcs.episciences.org/826/pdf)

The finite prefixes of Figure 6 in Laroussinie, Markey and Oreiby have a sink and four states per level. At an ordinary root each of the first player's three moves admits a reply leading to the ordinary root one level down. A primed root has a fourth move whose three successors are the b-labelled state, the root itself and the absorbing a-labelled state. Thus the first player can enforce `b R (a ∨ b)` exactly at the primed root of each pair. The test a ∨ b includes the first occurrence of b. [Formalization](ATL/Expressiveness/ReleaseFamily.lean) · [Figure 6 and Theorem 4.3](https://lmcs.episciences.org/826/pdf#page=21)

The theorem `finiteCGS_release_not_definable` quantifies over all two-player, two-proposition `FiniteCGS` tables. For every candidate with m syntax nodes, `finite_separating_pair` gives two states of one CGS with exactly 4m+1 states. The candidate agrees at both, while agent 0 can enforce the release objective only at the primed root. The correspondence with the figure preserves every formula and the strategic objective. [Indexed CGS and theorems](ATL/Expressiveness/FiniteRelease.lean)

## Reproducing the verification

From the repository root with the toolchain pinned in `lean-toolchain`, run

```sh
lake build
lake env lean Audit.lean
lake env leanchecker -v ATL
lake env lean checks/KernelDependencies.lean
```

Use `import ATL` to load the library. `Audit.lean` displays the satisfaction signature and reports the axiomatic dependencies of theorems and examples. The [dependency walk](checks/KernelDependencies.lean) checks the union of reachable axioms without using imported axiom summaries. See the [audit instructions](docs/audit-2026-12-13.md#reproduction) for the replay and additional checks.

[Project checkpoint](ESTADO.md)
