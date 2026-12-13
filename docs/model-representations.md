# Which game representation does the theorem use?

[Scope](../SCOPE.md) · [Catalogue](../THEOREM_CATALOGUE.md) · [References](../BIBLIOGRAPHY.md)

**Review status.** The transfer arguments and tests below are on paper. Lean already proves [invariance at related points](../ATL/Model/Bisimulation.lean#L75) for the all-coalition relation. Defining the ATS carrier, constructing the translations and verifying their costs are separate tasks.

## From the conference paper to the journal

The [FOCS 1997 record](../BIBLIOGRAPHY.md#ahk97) identifies the first publication. The Berkeley report [AHK98](../BIBLIOGRAPHY.md#ahk98) explicitly identifies that paper as preliminary. The following comparison uses the report for the early definitions. The exact proceedings text still needs collation. [LMO08 §2.2](../BIBLIOGRAPHY.md#lmo08) independently attributes the ATS presentation to the original work.

| Question | AHK98 §§2.1, 3.1–3.2 and Thm. 5.1 | AHK02 §§2.1, 3.1–3.2 and Thm. 5.2 |
|---|---|---|
| What does a player select? | One member of a nonempty family of sets of possible next states | A legal local action index |
| What fixes the next state? | The intersection of all chosen sets must be a singleton | A total function of the joint action |
| What does a strategy observe? | Finite nonempty state histories | Finite nonempty state histories |
| Which operators are primitive here? | Boolean operations and strategic X, G and strong U | Same temporal grammar |
| What must the time analysis count? | Joint choices can greatly outnumber the entries of the families of sets | One explicit transition entry for each state and complete profile |

Keep the [finite CGS](../ATL/Model/FiniteCGS.lean) as the reference model. With menu sizes dₐ(s), write Dₛ = ∏ₐ dₐ(s) and m = ∑ₛ Dₛ. Two different profiles leading to the same successor count twice. The journal uses m and a fixed proposition alphabet. For explicit tables the targets remain PTIME-completeness and the O(mℓ) implementation bound, with the distinct encoding obligations in [MC-005–008](../THEOREM_CATALOGUE.md#model-checking).

[LMO08 Defs. 2.2–2.3 and §3](../BIBLIOGRAPHY.md#lmo08) explain the importance of the input description. In an ATS, count the states and the sum of cardinalities of listed choices. In an implicit CGS, count the states and the ordered guards, where the first matching guard wins. With variable agent count the respective model-checking classifications are Δ₂ᴾ-complete and Δ₃ᴾ-complete. A loop over all profiles can already be exponential in these descriptions. With a fixed number of agents the product of explicitly listed menu counts is polynomial, with degree depending on that number.

**Grammar check for MC-010–011.** The recursive formulas on pp. 10 and 13 of [LMO08](https://arxiv.org/pdf/0804.2435#page=10) start with truth and use a strategic strong U, Boolean operators and two occurrences of EX around one copy of the preceding formula. Here EX is grand-coalition X. The construction already has atoms for a tautology. Thus the hardness instances fit the original grammar, with polynomial tree length even when coalitions are explicit. For membership replace G by strategic release with false left operand in the larger language. This preserves the right operand once. These observations address syntax. The oracle computations and hardness reductions themselves still need proofs.

## ATS to CGS

Take one action per available set and map a full profile to the unique member of its intersection. This gives a direct translation at the same states. For a fixed coalition proposal, the possible successors are the states in the proposed intersection **that can be completed**. If an actual successor belongs to all proposed sets, retain the outsiders' choices from a profile reaching that successor and replace the insiders' choices. The new intersection still contains that state and uniqueness forces it. The empty coalition ranges over all actual successors.

As a test, let one player have the single set {u,v} and the other the single set {u}. Only u occurs at the next step. Counting v as an outcome of the first player's move would give a false one-step test. The [Lean compatibility predicate](../ATL/Game/Basic.lean#L30) already asks for a full witness.

For an implicit encoding, the guard for target t conjoins over players the disjunction of local choices containing t. Exactly one guard succeeds. Append a final true guard with any legal target if required by the syntax. For an explicit encoding enumerate the product. The difference in output sizes is compatible with identical truth at every state.

## CGS to ATS with coverage of every state

[LMO08 Def. 4.1 and Thm. 4.2(3)](https://arxiv.org/pdf/0804.2435#page=18) require a relation covering both state sets. The displayed carrier on p. 20 records an arrival via a previous state and a complete profile. A state with no incoming transition has no such record.

**Small test.** Take a single player with one move at each of s and t. Both moves lead to t. Let p hold only at s. Every arrival record projects to t. No relation matching atomic labels can cover s in that construction. Forward totality guarantees an outgoing edge at s but does not supply an incoming edge. This is a coverage issue for the displayed construction. The following modification preserves the intended theorem.

For a nonempty finite set of players, form the disjoint union of

- a start copy start(s) for every state s, projecting to s, and
- a record hit(s,m) for each full legal profile m at s, projecting to δ(s,m).

Copy every label by this projection π. At **any** copy projecting to s, offer player a for each action i the set

$$
U(s,a,i)=\{\mathrm{hit}(s,m)\mid m_a=i\}.
$$

Each set is nonempty by completion. Different choices of the same player give disjoint nonempty sets. A complete choice has exactly the record hit(s,m) in its intersection. In particular the successor uses the **new** profile, independently of the profile that produced the current copy. No transition needs to enter a start copy.

Relate s to every copy projecting to s. The start copies cover all original states and every copy has a projection. For each coalition in either direction, match the same local actions. The image of the compatible successor records is precisely the set of compatible CGS successors, including for the empty and grand coalitions. These are the two move clauses of [AlternatingBisimulation](../ATL/Model/Bisimulation.lean#L65) once the ATS is interpreted as above. The existing theorem then transfers every original ATL formula. The extra start copies require no special treatment of histories.

**Output accounting.** For n states and k players there are n+m copies. Write rₛ = 1 + the number of profiles arriving at s, counted across all source states. Each of the rₛ copies has kDₛ listed state memberships since each player partitions the Dₛ records. Thus the total is

$$
k\sum_s r_s D_s \le k(m+m^2).
$$

This counts memberships only. Under an indexed, explicitly enumerated input of size N charging k, n and m, this part is O(N³). A streaming or array construction must also number records, write menus, copy labels and account for index widths. Under a fixed alphabet and unit-cost indices the displayed memberships can be emitted by visiting each outgoing profile once per copy and appending its record to one list per player. This paper count does not certify the exact printed time estimate under a different cost convention.

## Which coalitions must be matched?

[AHKV98 pp. 13–16](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf#page=13) uses a positive-normal-form fragment and a fixed coalition A in the simulation clauses. Thm. 6 concerns one direction of preservation. The two move clauses on p. 16 exchange the systems while keeping A fixed. The wording of Thm. 9 also allows modalities for its complement. Before transferring that wording, test whether the same relation matches moves of the complementary coalition.

**A test for the literal fixed-A clauses.** Use two agents a and b. Each ATS consists of a root and four absorbing states indexed by a row and a column. Agent a chooses the set of states in a row and b chooses a column. The intersections are singletons. At an absorbing state both have just its singleton. The roots have identical labels. The following entries are the truth values of p at the four distinct successors of each root.

| Move of a | Left, b=0 | Left, b=1 | Right, b=0 | Right, b=1 |
|---|---:|---:|---:|---:|
| 0 | 1 | 0 | 1 | 0 |
| 1 | 1 | 0 | 0 | 1 |

Relate the roots and all pairs of absorbing states with equal labels. For A = {a}, every row offers both labels in both games. For each row on either side take any row on the other side. Each column reply there can be matched here by a column giving the same label. The absorbing states trivially match. This verifies the two printed row conditions. Yet ⟨⟨{b}⟩⟩X p is true only on the left. Exchanging the systems does not exchange the players.

Thus the fixed-A clauses alone do not justify preservation for both coalitions on these ATSs. This is a test of the stated definitions, without assuming an erratum or a particular intended repair. If a fragment mentions both coalitions, require move matching for both. In the repository, [MatchesMovesAt](../ATL/Model/Bisimulation.lean#L13) already quantifies over **every** coalition. This test leaves EQ-001 and EQ-002 intact. A pointwise invariant, a relation covering entire models and a characterization of a restricted positive fragment are three separate claims.

## Reproducible checks

The [finite checks](review-checks.md) enumerate the two-state conversion and check the row example. They are independent diagnostics. The general correspondence and the precise complexity bounds remain Lean targets REP-004–005 and EQ-006.
