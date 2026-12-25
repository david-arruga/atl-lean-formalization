# Phase I · Independent work after the REP-004 review

25 December 2026 · [ATL25-01](atl25-01.md) · [Catalogue](../THEOREM_CATALOGUE.md) · [Dependency map](../ROADMAP.md#dependency-map) · [R24-01 inventory](../sessions/20261224T124700-ad1eb15d.md#pending-dependency-review) · [R24-02 checks](../sessions/20261224T134310-585dad4c.md)

**Next independent task · SAT-025.** REP-006, FP-014, SAT-012 and SAT-029 have passed the [ATL25-01 verification](../sessions/20261225T183835-df352927.md). Seventeen IDs remain partial or open. The scope and the R24-02 conditions for reopening REP-004 are unchanged. **SAT-025 remains partial.** The isolated [candidate b28f8ed7](https://github.com/david-arruga/atl-lean-formalization/commit/b28f8ed7f74bb71bde5df0ada47274ab0059e107) proves the four word equivalences for every input and linear output lengths. It has focused checks only. The polynomial writer remains open. See the [integration sequence and first missing lemma](../ESTADO.md#next-block).

## Completed comparisons

| Target | Main result | Boundary |
|---|---|---|
| REP-006 | [Same-signature and general comparison](../ATL/Model/MooreSatisfiability.lean) | The uniform witness is a special case of the full class. |
| FP-014 | [Two strategies and both polarities](../ATL/Model/FiniteEvaluation.lean) | Image-finiteness for comparison with ordinary positional truth. |
| SAT-012 | [Finite machine](../ATL/Satisfiability/TreeMachine.lean) and [alphabet](../ATL/Satisfiability/TreeAlphabet.lean) | SAT-030 remains separate. |
| SAT-029 | [Counted shared sweeps](../ATL/Complexity/SATMatchingExecution.lean) | Candidate/profile calls on explicit masks. |

## Moore synchronous frames

[GS09, Defs. 2.1–2.2](https://arxiv.org/pdf/0803.2306#page=4) allow a nonempty finite set of agents and positive finite menus depending on player and state. States need not be finite. [Defs. 6.2–6.3 and Thm. 6.4](https://arxiv.org/pdf/0803.2306#page=45) concern a full product. A local action can depend on the current global state. Its **resulting coordinate** may depend on that state and the player's own action. No other player's current action can enter this function. Ordinary Boolean definitions translate implication and disjunction in both directions. Keep the original strategic X, G and U. Use the same nonempty signature throughout, including agents absent from the annotations.

### Objection to the isomorphism shortcut

Consider two agents with two moves each and five states modulo 5. From s let the joint action (i,j) lead to s+1+2i+j modulo 5. Every row hits the other four states exactly once. Every state is reachable. This satisfies row injectivity in Definition 6.3. In a product with five elements one of the two factors has size one. Varying that player's move cannot change the singleton coordinate, and cannot change the other player's coordinate by Definition 6.2. That contradicts injectivity. Thus one cannot assume an isomorphism on the original carrier from row injectivity alone. The [finite check](../sessions/20261224T134310-585dad4c.md#fivelean) tests row injectivity, coverage and the cardinality obstruction. This objection leaves the satisfiability claim in Theorem 6.4 intact.

### Construct a product instead

For a uniform move type D with a fallback action and a source transition δ, fix an agent a₀. Use the entire product of local memories S × Option D. At a copy of s put (s,none) in every coordinate. Define a total projection π. Read the stored state s at a₀. If that entry has no action, return s. Otherwise apply δ at s to all stored actions, using the fallback for any missing field. This convention interprets even inconsistent tuples. At x player a writes (π(x),some j(a)). The new coordinate depends on x and j(a) alone. For any tuple x and joint action j the projection of the updated tuple is exactly δ(π(x),j). Pull labels back along π.

The [product step](../ATL/Model/Moore.lean) provides the split projection, local control, commutation for **all** tuples and preservation of satisfaction via the [history transfer](../ATL/Model/Transfer.lean). Pointwise preservation avoids assuming that an observed successor uniquely identifies the previous action. On finite uniform sources the product has (|S|·(1+|D|))^n elements. This is a witness count, without an efficiency claim.

The [tested specialization](../sessions/20261224T134310-585dad4c.md#bridgeprobelean) takes an arbitrary pointed model over Fin n with n positive. It uses FinalTree.Folded.finite_model_of_satisfies with f.baseAtom. A uniform finite product suffices as the existential witness. Quantification over products in the class definition must still allow different coordinate types, state-dependent menus and infinite carriers.

Place the local functions **before** the universal joint move. Equivalently, test agreement at each player against every pair of joint moves with the same action there. A local action can always be extended by choosing one legal action for every other player. See the [dependent-menu test](../sessions/20261224T134310-585dad4c.md#menuslean). It allows observation of the full current state and rejects swapping the updates of two players. Choosing a fresh function after seeing the profile would accept even this swap.

[Verified comparison](atl25-01.md#rep-006--which-frames-are-compared). The forward implication instantiates the construction at the folded witness, with both zero indices justified. The reverse implication retains the same pointed model and valuation.

## Evaluation games

[GKR18, Def. 2.2 and Remark 3.4](https://arxiv.org/pdf/1602.07667#page=9) make G the instance of release with false as left operand. Inspect the printed overbar. The opponent of the current verifier chooses the natural bound and stopping time for G. The verifier still chooses the coalition move before the response. At zero steps the current state counts. In the corresponding F rule the verifier controls the bound. A rule sharing the same controller for both fails on the deterministic two-state path from a true atom to a permanently false atom. The verifier could choose zero and spuriously win G.

[Verified evaluation game](atl25-01.md#fp-014--who-chooses-the-deadline). The result combines the claims of Theorems 4.29 and 5.1 on the common fragment. Theorem 5.6 alone gives the bounded compositional comparison.

## Automata

[GvD06, Def. 48 and Thms. 50–51](../BIBLIOGRAPHY.md#gvd06) require language equality before reducing to nonemptiness. The [signed construction](atl25-01.md#sat-012--from-local-obligations-to-infinite-branches) proves both inclusions at every positive common menu size. Use the existing [sufficient branching degree](../ATL/Completeness/Branching.lean) in the reduction. The next automata question is the separate SAT-030 clock.

## Inventory by next decision

See also the [checked dependency paths](../sessions/20261224T134310-585dad4c.md#dependency-based-triage).

The [roadmap groups](../ROADMAP.md#dependency-map) give the broad prerequisites. The order here weighs new use, risk of convention drift and how much existing proof can be reused. It is not a claim that one group imports another.

| Priority | ID and current state | Depends on and why pursue it | Risk and minimum evidence |
|---|---|---|---|
| Review | REP-004 · Partial | Read the [translation tests](rep004-cost-tests.md). Both translators exist. | High attribution risk. Reopen for evidence on the representation or a concrete missing implication. |
| First | SAT-025 · Partial | [CTL semantics](../ATL/Satisfiability/CTLReduction.lean), support and encoding. Reusable lower-bound transfer. | Medium. Arbitrary finite serial AX/AG inputs, four signature conventions and a paid polynomial writer. |
| Then | SAT-019 · Open | Regions and support. Basis for the tableau. | Medium. Specify closure, positive and negative temporal fulfillment and both conversions. |
| Then | SAT-020 · Open | SAT-019 and tableau rules. Independent decision route. | High. Termination, preservation of satisfiable branches and positional model extraction for tight inputs. |
| Then | SAT-030 · Open | SAT-012. Converts the language theorem into an algorithm. | High. Prove the accepting-run conversion and bound the alphabet, directions and finite game for fixed player count. |
| Input comparisons | MC-009 · Open | Explicit CPre and encoded dimensions. Tests the source of the bit convention. | Medium. One state, fixed layout and uniformity. Include the equal-arity restriction of the circuit proof. |
| Input comparisons | REP-005 · Open | Ordered Boolean guards, explicit table, ATS presentation. Reuses semantics. | High. State four independent clocks, ordering, guard default, intermediate costs and output. |
| Input comparisons | MC-011 · Open | Listed intersections, witness verification and oracle access. | High. NP and second-level deterministic upper and hardness proofs with variable players. No detour through an exponential table. |
| Input comparisons | MC-010 · Open | Ordered guards, quantified profiles and oracle access. | High. Second-level existential predecessor and third-level deterministic checking, both lower bounds on the common grammar. |
| Fragments | SAT-026 · Open | [Three blocks](fragment-reductions.md#flat-formulas-already-using-only-x), encoding and support. Reuse for the broader flat fragment. | High. Tight, variable agents. Verify X-only hardness and both upper bounds. |
| Fragments | SAT-021 · Open | SAT-026 hardness and the paper's Boolean operands. | High. Account for R separately and prove membership and hardness for the exact flat grammar. |
| Fragments | SAT-022 · Open | Fixed-signature membership, CTL transfer and a verified one-letter hardness source, possibly SAT-027. | High. Retain one atom, fixed positive players and a polynomial reduction. |
| Fragments | SAT-023 · Open | [Block semantics](fragment-reductions.md#fixed-length-blocks), regions and calculus. Distinct from hardness. | High. Polynomial map in both satisfiability directions, finite plan menus, G and U. |
| Reserve | MC-012 · Open | Alternating graph route. | High. Acyclic log-space construction, timeout and terminal conventions, no universal sinks. |
| Reserve | MC-013 · Open | Addressed polynomial machine computation. | High. Logarithmic address width, port choices, single-tape bridge and log-space output. |
| Reserve | SAT-027 · Open | CTL marker route if needed for SAT-022. | High. One-letter finite serial AX/AG markers with no extra operators and polynomial cost. |
| Reserve | SAT-031 · Open | Exponential addressed circuits. | High. Tagged predecessor check, descending rank and polynomial writer on canonical outputs. |

The reserve entries already have a role in the catalogue. Activating a second hardness proof requires a concrete reason. No additional route is proposed here.
