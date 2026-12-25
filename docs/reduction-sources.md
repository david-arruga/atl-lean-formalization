# Two hardness reductions for classical ATL

[Catalogue](../THEOREM_CATALOGUE.md) · [Sources](../BIBLIOGRAPHY.md) · [Encoding conventions](../SCOPE.md#complexity-conventions)

**Status.** The alternative arguments below provide context for the [direct machine proofs](machine-choice.md). Lean now verifies [explicit model-checking completeness](../ATL/Complexity/ExplicitComplete.lean) and [supplied-signature SAT completeness](../ATL/Complexity/SuppliedComplete.lean) for the project languages. Other signatures and alternative reduction sources have distinct catalogue entries.

| Target | Source | Data produced by the reduction | Acceptance test |
|---|---|---|---|
| MC-007 | Alternating logarithmic space | An explicit two-player turn-based game and a start state | One fixed ATL eventuality |
| SAT-011, SAT-013–014, SAT-017–018 | Alternating polynomial space | A formula with indexed atoms, Boolean connectives, X and G | Existence of a pointed model |

## Shared machine assumptions

[CKS81](../BIBLIOGRAPHY.md#cks81), Thms. 2.5–2.6 and Cor. 3.5–3.6, supplies the two equalities P = ALOGSPACE and EXPTIME = APSPACE and the termination normalization. For hardness, fix a language in the indicated deterministic class and then fix its alternating machine. Only the input word varies. Choose a space-constructible bound S at least logarithmic. Use a normalized machine for which every computation branch halts within an exponential in S. For logarithmic S this is a polynomial in the input length.

Use accepting, rejecting, existential and universal states. A nonterminal configuration has a finite nonempty list of legal alternatives. Resolve empty lists according to the machine convention before the reduction, for example by turning an empty universal choice into acceptance under vacuous conjunction. Use explicit boundary checks and include any clock in the space analysis. An accepting computation tree keeps one child at existential nodes and all required children at universal nodes. Its leaves accept.

A future proof needs a machine model, an acceptance definition, the normalizations with their resource bounds and the class inclusions used for hardness. A theorem conditional on those inclusions should expose the hypotheses. A citation alone does not give Lean evidence.

## Fixed-formula model checking

[AHK02 Thm. 5.2](../BIBLIOGRAPHY.md#ahk02) uses alternating graph accessibility. [I81 Prop. 6](../BIBLIOGRAPHY.md#i81) gives the acyclic source and sketches hardness. Here is a route that makes the source construction explicit.

1. For an input of length n, encode a configuration by the finite control, input position, work heads and logarithmically many work cells. This takes O(log(n+2)) bits. Enumerate all codes, including unused ones. Choose a polynomial time limit B from normalization. Form vertices (t,c) for layers 0 through B and codes c, plus two sinks Win and Lose. Start at the initial configuration in layer 0.
2. Malformed codes go to Lose. Send valid halting configurations to their corresponding sink **before** testing timeout. A nonterminal at B goes to Lose. Every other nonterminal goes to its successor codes in the next layer. Use OR for existential choice and AND for universal choice. Single-edge routing vertices and both sinks can be OR. The graph is acyclic and has no AND sinks. Backward induction gives exactly the acceptance value of the initial configuration. Unreachable codes do not affect it.
3. Use one game state per vertex. Player 0 chooses the outgoing edge at OR, player 1 at AND. The other player has a singleton menu. Give both sinks their own self-loop. Label just Win by p and use the fixed formula ⟨⟨{0}⟩⟩F p, expanding F by strong U with a tautological guard over p.
4. Win succeeds at time zero. Lose can never reach p. Before the sinks, the predecessor test for player 0 is disjunction at OR and conjunction at AND. Induction backwards over the original layers proves equivalence. The self-loops are handled by the two base cases.
5. For a log-space many-one reduction, stream a numbered table to a write-only output. Use counters for layer, code and local choice. A constant number of codes, offsets, counts and successor indices fit in logarithmic space. Read the input symbol by rescanning the read-only word. Number vertices by fixed blocks of equal code width with two reserved sink indices. Recompute sizes in an extra pass if a header needs them. Each state has bounded outdegree for the fixed machine. There are polynomially many records. No reachability test or stored graph is needed.

This proves the intended lower bound on paper even on a restricted family. It leaves the encoded upper bound MC-006 and the O(mℓ) implementation analysis MC-005 independent.

### Sink convention and finite diagnostic

I81 requires a nonempty successor set at an AND vertex distinct from the target. [GHR95 A.2.3](../BIBLIOGRAPHY.md#ghr95) writes the universal clause without this condition. Take an isolated AND start and a different target. Under vacuous conjunction the start succeeds. After adding a self-loop at that start the eventuality fails. To translate a general DAG with that vacuous convention, route each non-target AND sink to the target instead. For I81, keep the losing self-loop. The machine construction above avoids this difference altogether.

As a diagnostic, enumerate vertices 0 through n−1 for n from 1 to 5. At i choose any subset of lower-numbered vertices as successors. Enumerate each AND/OR labelling, singleton target and start. This exhausts ordered DAGs in that orientation, including disconnected vertices. Compare the bottom-up source recurrence against the least attractor after totalizing sinks by self-loops.

| n | Pointed cases | Disagreements with I81 | Disagreements with vacuous AND |
|---:|---:|---:|---:|
| 1 | 2 | 0 | 0 |
| 2 | 32 | 0 | 6 |
| 3 | 576 | 0 | 146 |
| 4 | 16,384 | 0 | 4,718 |
| 5 | 819,200 | 0 | 253,146 |
| **Total** | **836,194** | **0** | **258,016** |

There were zero disagreements under either reading when AND sinks were excluded. The differences count starts whose truth changes, including predecessors of sinks. This finite enumeration is a reproducible check of two recurrences. It does not exercise the Lean evaluator or certify a complexity theorem.

<details>
<summary>Reproduce with Python 3.10+ and the standard library</summary>

```python
from itertools import product

for n in range(1, 6):
    cases = points = i81_diff = vacuous_diff = no_and_sink = 0
    for adj in product(*(range(1 << i) for i in range(n))):
        for owners in range(1 << n):
            def is_and(i):
                return bool(owners & (1 << i))

            has_sink = any(is_and(i) and not a for i, a in enumerate(adj))
            for t in range(n):
                cases += 1
                points += n

                def evaluate(require_nonempty):
                    good = 1 << t
                    for i, a in enumerate(adj):
                        if is_and(i):
                            wins = not (a & ~good) and (a or not require_nonempty)
                        else:
                            wins = a & good
                        if wins:
                            good |= 1 << i
                    return good

                expected = evaluate(True)
                other = evaluate(False)
                attract = 1 << t
                for _ in range(n):
                    prev = attract
                    for i, a in enumerate(adj):
                        succ = a or (1 << i)
                        wins = not (succ & ~prev) if is_and(i) else succ & prev
                        if wins:
                            attract |= 1 << i
                    if prev == attract:
                        break
                i81_diff += (expected ^ attract).bit_count()
                vacuous_diff += (other ^ attract).bit_count()
                if not has_sink:
                    assert expected == other == attract
                    no_and_sink += 1
    print(n, cases, points, i81_diff, vacuous_diff, no_and_sink)
```

The six output columns give n, graphs with owners and target, pointed cases, I81 differences, vacuous differences and graphs with owners and target but no AND sink.

</details>

## Finite serial CTL satisfiability

[MMTV08 §2 and Thm. 3.2(iii)](../BIBLIOGRAPHY.md#mmtv08) explicitly interprets CTL over **finite serial** graphs and includes the pair {AX, AG} with full Boolean connectives in the EXPTIME-complete cases. [M11 Lemma 3.7](../BIBLIOGRAPHY.md#m11) supplies the detailed machine argument. This is a more direct source for SAT-011 than the reference to dynamic logic in [EH85 Remark 5.2](../BIBLIOGRAPHY.md#eh85).

The following adaptation uses polynomial-time reductions and generates a small Boolean basis directly. This avoids any assumption that expanding arbitrary Boolean gates into formula trees is cheap.

### Configuration formula

For a fixed alternating polynomial-space decider use a bounded single tape, including the input and any clock, of polynomial length s ≥ 1. Converting to this convention must preserve acceptance, all-branch termination and polynomial space. Use atoms for the control state, the head position and each cell-symbol pair. Write

**Init ∧ AG(WellFormed ∧ ¬Reject ∧ Copy ∧ Step).**

- **Init** fixes the complete initial configuration, including blanks and boundary conventions.
- **WellFormed** requires exactly one control state, exactly one head position and exactly one symbol per cell. Use a disjunction for existence and pairwise exclusions for uniqueness.
- **Copy** includes (¬Headᵢ ∧ Cell(i,β)) → AX Cell(i,β) for each position i and symbol β. Every successor preserves every unscanned cell.
- **Step** has a clause for each nonterminal control state, head position i and scanned symbol. Under that antecedent, each legal transition contributes EX(State′ ∧ Headⱼ ∧ Cell(i,β)), specifying the new control, destination head position and written symbol. Combine these obligations by disjunction for existential states and conjunction for universal states. Encode an illegal boundary crossing as a rejecting alternative according to the normalized machine. Accepting states have no transition obligation and admit a self-loop.
- Write EX χ as ¬AX ¬χ. Eliminate implication and conjunction using negation and disjunction with one copy per operand. Only AX and AG remain as temporal constructors.

**If the machine accepts**, label an accepting computation tree with the configurations and loop at each accepting leaf. Finite branching and the branch bound give a finite model. Copy holds on the added loops. The initial label, global consistency and every required successor obligation hold.

**If the formula holds**, start at the initial state. At each existential configuration keep one witnessed legal alternative. At each universal configuration keep a witness for every required alternative. Copy and uniqueness ensure that each retained edge is the intended machine step. Extra graph edges can be ignored in this extraction. Duplicate witnesses as tree nodes if necessary. All selected nodes are reachable, so AG excludes rejection there. Termination of the machine rules out infinite selected branches, leaving a finite accepting tree.

**Why termination matters.** A nonterminal machine with just a self-transition could satisfy these local clauses forever on a singleton graph without any accepting computation tree. Seriality alone cannot exclude this behaviour. This is where the normalization in CKS81 is used.

**Size.** With fixed control and alphabet there are O(s) propositional indices. Pairwise head exclusions cost O(s²) occurrences. All other listed local families have O(s) occurrences with bounded transition lists. Binary indices and fixed constructor tags give O(s² log(s+2)) bits under this encoding including a conventional index-width header. Nested loops over the position indices generate the tree in polynomial time. This estimate is for the proposed construction, separate from the source papers’ reduction models.

## One translation for four signature conventions

Translate atoms and Booleans homomorphically. Send AX χ to ⟨⟨∅⟩⟩X T(χ) and AG χ to ⟨⟨∅⟩⟩G T(χ). The existential abbreviation still uses only the empty coalition. No coalition in the substantive translation needs to identify the full set of players.

**Forward.** Realize the finite serial graph over any selected nonempty finite signature. One player chooses a successor at each state and every other menu is a singleton. To use a state-indexed menu, redirect illegal proposals to one legal successor. The underlying relation and valuation are unchanged.

**Backward.** Forget choices and keep an edge exactly when some complete profile produces it. The finite CGS gives a finite serial graph. The empty coalition leaves all graph paths possible. Structural induction, or the general [CTL embedding](../ATL/CTL/Embedding.lean), recovers source truth even when previously unnamed agents control moves. For arbitrary state spaces over a positive finite signature with an available atom, first apply [finiteSatisfiable_of_satisfies](../ATL/Completeness/FiniteModel.lean) after indexing players and atoms.

| [Convention](../SCOPE.md#agent-conventions-for-satisfiability) | Output | Reason |
|---|---|---|
| Fixed | T(φ) over the given nonempty finite signature | The designated controller is needed only in the forward witness. |
| Supplied | Supply a singleton signature and T(φ). | The instance fixes the only player. |
| Tight | ¬(P ∨ ¬P) ∨ T(φ), where P = ⟨⟨{a}⟩⟩X p | The false disjunct makes the support exactly {a}. |
| General | Use T(φ) over a singleton. | Empty support leaves its sole player available as an outsider. |

Reuse an atom p of the configuration formula. The padding avoids dependence on a convention for tight formulas with empty support. It does not make tight and general satisfiability equivalent on arbitrary formulas. The same padding also works for the one-fresh-player convention when a strict extension is required.

For fixed k players, each empty mask uses k zero bits. The other reductions use width one. In the general problem, an extended witness is quantified over semantically. The reduction never writes masks for the unknown extension. Define lifting of annotations when the carrier changes. Include headers, atom indices, padding and treatment of malformed source strings in any total reduction. A direct machine-to-formula map takes arbitrary words and always produces well-formed instances.

### Proof boundary

- [CTLReduction](../ATL/Satisfiability/CTLReduction.lean) already handles full CTL at one player and compares payload sizes. The general embedding proves satisfaction on a given underlying graph. [The direct machine reductions](machine-choice.md#tight-and-general-hardness) now include the fragment proof, lifting, tight padding and polynomial writer time. [FixedMask.transfer](../ATL/Complexity/FixedMask.lean) accepts every formula satisfying [HardFragment.Small](../ATL/Complexity/HardFragment.lean) and every positive player count. [TightPad.tight](../ATL/Complexity/TightPad.lean) accepts any one-player tree and any available atom. Only the existing machine writers require the special generated formulas.
- **SAT-025 remains partial.** The isolated [candidate b28f8ed7](https://github.com/david-arruga/atl-lean-formalization/commit/b28f8ed7f74bb71bde5df0ada47274ab0059e107) proves the four word equivalences for every input and linear output lengths. It has focused checks only. The polynomial writer remains open. The [source language](../ATL/Complexity/SerialHardness.lean) excludes other CTL formulas even if they are satisfiable. An identity map on unverified input would accept a satisfiable existential next formula. Check the header, syntax, indices and fragment before writing. See the [next lemma](../ESTADO.md#next-block).
- This route establishes finite CGS hardness without the [unguarded global K transfer](../ARCHITECTURE.md#modal-reduction). Comparison with the ATS statements of WLWW06 still requires a representation bridge or a separate proof on that carrier.
- Membership for the general problem still needs control of the number of unnamed players, for example SAT-016. The source formula uses a growing atom vocabulary. It does not settle the single-variable target SAT-022.
