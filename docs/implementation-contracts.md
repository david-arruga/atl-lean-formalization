# Contracts for the next Lean modules

[Roadmap](../ROADMAP.md) · [Catalogue](../THEOREM_CATALOGUE.md) · [Scope](../SCOPE.md)

These are proposed theorem statements and encoding choices. The existing typed semantics remains the specification. None of the proposed word decoders, machine bounds or new public declarations is claimed as a Lean result here.

## The first change to verify

Add a small agreement module importing [Decision](../ATL/Satisfiability/Decision.lean) and [EliminationTruth](../ATL/Satisfiability/EliminationTruth.lean), then export it from [ATL](../ATL.lean). Keep the two implementations independent below the new module. The [audited diagnostic](audit-2026-12-13.md#signature-agreement-and-counterexample) supplies checked prototypes. The public result needs the following statements, with the original Boolean polarities.

| Parameters | Statement |
|---|---|
| k positive, p atoms, input f over these indices | Elimination returns rejects f = false iff FiniteSatisfiable f.decode. |
| Same signature, any base in Fin p | The certificate check returns true iff rejects f = false. Equivalently its Boolean result equals the negation of the rejection flag. |
| k = 0, p = 1 | A lone atom is accepted by generic elimination and has no witness in FiniteCGS. Retain this as a regression example. |

The first direction uses [accepts_iff_satisfiable](../ATL/Satisfiability/EliminationTruth.lean#L58) followed by [finiteSatisfiable_of_satisfies](../ATL/Completeness/FiniteModel.lean#L43). For the converse use the table's own model. The second row then follows from [check_correct](../ATL/Satisfiability/Decision.lean#L68). A well-formed formula in the six-constructor grammar contains a leaf. Recursing down the first operand where necessary extracts an atom, so the public statement in the first row need not take a separate base argument. The checker still has an explicit base parameter. A language with primitive constants would need a different argument.

**Acceptance test.** Check the public statements via an import of ATL alone. Include a satisfiable atom, an unsatisfiable conjunction, a nested strategic example and the zero-player boundary. Confirm that neither elimination nor the finite model theorem imports the new agreement module. Replay the expanded module set, inspect the new declarations and update [Audit.lean](../Audit.lean). Do not use the unbounded search as the runtime witness for elimination.

## Signature and invalid-input policy

The internal generic semantics continues to admit zero agents. The proposed public decision languages quantify over positive finite agent sets. For wire formats use a parser returning either a well-formed instance or failure. Every language on words rejects failed parses. Rejection of an ill-formed word is a parsing convention. It makes no claim that a decoded formula is unsatisfiable.

| Input | Meaning or required result |
|---|---|
| Supplied k = 0 | Reject at the public boundary. The generic theorem retains its original quantifiers. |
| Positive k, a modality with all-zero mask | Valid empty coalition. All profiles are possible. |
| k positive, formula names fewer than k players | Use all k players in the supplied problem. Replacing k by the support can change satisfiability. |
| Tight support empty | No positive exact carrier exists. Reject this instance in the proposed positive-player tight language and record the reason separately from a logical refutation. |
| General support empty | Use one fresh player. For nonempty support add one fresh player as well, using dummy expansion for a tight witness and bundling for strict extensions. |
| Zero atoms, unrecognised tag, extra bits, partial mask, out-of-range index, empty game, zero local menu or missing table entry | Fail parsing. A pointed game must include a valid initial state. |

For a fixed player signature, enforce its prescribed player count. The atom vocabulary may grow with the input in all four problems. For the supplied problem, include the carrier in the input. For tight and general formulas, a declared namespace provides positions for masks. Compute the union of the set bits, enumerate it in increasing order and transport each mask along that injective renaming. Unset positions in the namespace do not name players. This definition has no primitive grand-coalition abbreviation. A grand-coalition reference must already have been expanded relative to a specified carrier.

**Separating cases.** With only a, the conjunction ¬⟨⟨{a}⟩⟩X p ∧ ¬⟨⟨{a}⟩⟩X ¬p is impossible. An extra player can control the next value of p. With no player mentioned, p has a one-player model but no positive tight carrier. These tests are independent of whether the empty coalition itself is allowed. Compare [WLWW06 §3 and GS09 §2.4](../SCOPE.md#agent-conventions-for-satisfiability).

For a signature extension, preservation on an existing game with dummy moves, compression of a witnessing model by bundling outsiders, and equisatisfiability of the word translations are separate obligations. Prove matching of predecessor sets for all occurring coalitions before structural induction. A proof for the grand coalition of a fixed model cannot be used after unnamed players have been introduced.

## A reproducible encoding proposal

A concrete common format prevents each half of a completeness theorem from choosing a different language. This is a project convention, independent of the source papers. Review the following choices once before implementing them.

- A word is a finite list of bits. Encode a nonnegative header integer n by n ones followed by zero. Encode an index below a positive bound b using exactly $\max(1,\lceil\log_2 b\rceil)$ bits, most significant bit first. Reject an index ≥ b.
- A formula instance carries the player or namespace width k and the atom count p as headers, followed by one prefix tree. Tags 000, 001, 010, 011, 100 and 101 represent atom, negation, disjunction, X, G and strong U respectively. An atom carries its index. Each strategic tag carries k membership bits in player order before its operands. Use left-to-right operands. Require exact consumption. Width zero is permitted for a support namespace, subject to the policy above.
- An explicit pointed game instance carries positive k, p and state count q, then the starting index. For states in increasing order, list the p truth bits, k positive local menu counts and one successor index per full profile in lexicographic order, last player fastest. Follow this with the formula tree using the shared signature. Its definition agrees with the order of [profiles](../ATL/Model/FinitePredecessor.lean#L7). A well-formed input defines a FiniteCGS with an explicit interpretation of every array.
- Treat formulas as trees. The Boolean and temporal abbreviations have already been expanded. A succinct formula DAG or binary count of anonymous players is a separate representation. The payload matches [payloadBits](../ATL/Satisfiability/CTLReduction.lean#L8) with the chosen atom width. Header lengths and the game fields are additional.

**Parsing time on invalid words.** Maintain a remaining-length counter. When computing products of menu sizes, stop as soon as the remaining bits cannot hold the required entries. Saturating products at one above the remaining budget suffices because every successor uses at least one bit. A malformed header must not trigger an exponentially large allocation or loop. The formula parser can maintain pending operand slots and reject trailing data after the count reaches zero. Prove the two round trips on representable data and canonical valid words, a polynomial cost bound including failures, and semantic transport for reindexed or generated instances.

This format gives an explicit instance of the source problem. A theorem advertised for another encoding requires reductions of the appropriate strength. In particular a polynomial-time recoding alone does not transfer a log-space hardness claim.

## Validity and complements

Let W be the well-formed words for the chosen fixed-player language. Define Neg only by adding a negation to a valid formula body while preserving its header. For a valid word x, validity of x is equivalent to failure of satisfiability of Neg(x). For invalid x, both public decision languages answer false. Consequently the word-level validity algorithm must check W first. Raw complementation of a total SAT decider would accept malformed words.

For hardness of fixed-player validity, take any EXPTIME language L, reduce its complement to SAT and negate the resulting well-formed instances. This gives membership in L exactly when the output is valid. For a reduction that might emit invalid words, map those outputs to a fixed valid tautology before concluding the equivalence. Complement closure on all words and correctness of this repair both belong in the proof. Keep one available atom for the tautology.

## Abstract validity and source safeguards

The [localization argument](effectivity.md#the-localization-lemma) was rechecked against the two guarded constructors in [Derivable](../ATL/Deduction/Calculus.lean). Use a playable function at each state and the full powerset fixed points. With $I=G_\emptyset(B)$ one has $I\subseteq B$ and $I\subseteq C_\emptyset(I)$. Superadditivity with the empty coalition gives $I\cap C_A(Y)\subseteq C_A(I\cap Y)$. For the greatest scheme the test region is $I\cap\theta$. For the least scheme use $(S\setminus I)\cup\theta$. Each conclusion must itself be under empty-coalition G. A pointwise statement at the root alone is insufficient.

The resulting comparison uses soundness on all such frames and [finite validity iff derivability](../ATL/Completeness/FiniteModel.lean#L53) for a positive finite player signature and an available atom. Exact representation on the same outcome set is unnecessary. That separate theorem needs a principal empty-coalition filter on arbitrary domains. No existing finite completeness statement needs to be weakened. Arbitrary-premise completeness and compactness remain separate questions.
