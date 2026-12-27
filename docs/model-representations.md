# Which game representation does the theorem use?

[Scope](../SCOPE.md) · [Catalogue](../THEOREM_CATALOGUE.md) · [References](../BIBLIOGRAPHY.md)

**Review status.** Lean checks the pointwise results, the five-state test, the covering translation to indexed ATSs and the membership count below. The [listed-input compiler](listed-ats.md) validates and emits canonical binary games. Its [menu cursor](listed-ats.md#shared-menu-cursor) shares the measured sizes between profile generation and header emission. The [state comparison bound](listed-ats.md#state-identifier-comparisons) accounts for membership tests. [Selection](listed-ats.md#proposal-selection) accounts for action countdowns separately. [Set normalization](listed-ats.md#extensional-ats-size) preserves truth and bounds the model portion by $S(5+w)$ for extensional size S and state index width w. [Machine-time bounds](listed-ats.md#remaining-proof-obligations) and relation-testing complexity remain open.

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

**Grammar check for MC-010–011.** The recursive formulas on pp. 10 and 13 of [LMO08](https://arxiv.org/pdf/0804.2435#page=10) start with truth and use a strategic strong U, Boolean operators and two occurrences of EX around one copy of the preceding formula. Here EX is grand-coalition X. The construction already has atoms for a tautology. Thus the hardness instances fit the original grammar, with polynomial tree length even when coalitions are explicit. For membership replace G by strategic release with false left operand in the larger language. This preserves the right operand once. [ATL27-04](atl27-04.md) proves both ATS classifications under the stated input conventions, with separate semantics and pricing for R. For implicit games the physical quantifier and adaptive machine obligations remain under review.

## ATS to CGS

The [listed interface](listed-ats.md) computes the resolver from local lists instead of asking the caller for it. It checks all profiles. Failure of a singleton test rejects the entire input. On success every independent resolver satisfying the specified intersection law agrees with the emitted transition. The existing binary decoder and model checker apply directly.

[IndexedATS](../ATL/Model/IndexedATS.lean) names each local set by an index, so two indices may describe the same set. A supplied resolver must satisfy the singleton law for every joint choice. The [response theorem](../ATL/Model/IndexedATS.lean#L37) equates actual intersections with complementary proposals to compatible CGS outcomes. This representation requires no algorithm for computing the resolver.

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

Relate s to every copy projecting to s. The start copies cover all original states and every copy has a projection. For each coalition in either direction, match the same local actions. The image of the compatible successor records is precisely the set of compatible CGS successors, including for the empty and grand coalitions. These are the two move clauses of [AlternatingBisimulation](../ATL/Model/Bisimulation.lean#L53) once the ATS is interpreted as above. The existing theorem then transfers every original ATL formula. The extra start copies require no special treatment of histories.

[Arrival](../ATL/Model/Arrival.lean) checks the singleton property, matching, coverage and truth transfer for arbitrary nonempty player types. [The finite instance](../ATL/Model/Arrival.lean#L111) supplies a covering enumeration of length n + m. [Arrival regression](../checks/Arrival.lean) checks both the missing label on all hits and its recovery at the start.

**Output accounting.** For n states and k players there are n+m copies. Write rₛ = 1 + the number of profiles arriving at s, counted across all source states. Each of the rₛ copies has kDₛ listed state memberships since each player partitions the Dₛ records. Thus the total is

$$
k\sum_s r_s D_s \le k(m+m^2).
$$

[ArrivalSize](../ATL/Model/ArrivalSize.lean) checks the list contents, local lengths and upper bound directly by separating starts and hits. In particular k ≤ N and m ≤ N imply a bound of 2N³. This counts memberships only. Under an indexed, explicitly enumerated input of size N charging k, n and m, this part is O(N³). A streaming or array construction must also number records, write menus, copy labels and account for index widths. Under a fixed alphabet and unit-cost indices the displayed memberships can be emitted by visiting each outgoing profile once per copy and appending its record to one list per player. The count leaves construction time open.

The carrier also matches [GJ04 Proposition 16](https://home.ipipan.waw.pl/w.jamroga/papers/comparing04KRA.pdf#page=21), with explicit tags distinguishing the original states from the profile records. The [forward binary writers](arrival-wire.md) now account for identifiers, labels, menus, start and query. The expanded writer has a cubic bit bound at fixed player count and a counterexample to a uniform cubic bound. A self-contained dictionary gives a uniform cubic bit bound for the shared layout. Both preserve the same listed ATS. The [physical comparison](arrival-wire.md#comparison-with-lmo08) now accounts for the complete run to literal output with explicit assumptions.

## Which coalitions must be matched?

[AHKV98 pp. 13–16](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf#page=13) uses a positive-normal-form fragment and a fixed coalition A in the simulation clauses. The [source determinacy theorem](coalition-refinement.md#source-determinacy) gives a sufficient hypothesis and a uniform converse. The [complementary dual test](coalition-refinement.md#positive-next-and-dual-operators) examines the literal reading of Theorem 6 in the next fragment. The two move clauses on p. 16 exchange the systems while keeping A fixed. The wording of Thm. 9 also allows modalities for its complement. Before transferring that wording, test whether the same relation matches moves of the complementary coalition.

**A test for the literal fixed-A clauses.** Use two agents a and b. Each ATS consists of a root and four absorbing states indexed by a row and a column. Agent a chooses the set of states in a row and b chooses a column. The intersections are singletons. At an absorbing state both have just its singleton. The roots have identical labels. The following entries are the truth values of p at the four distinct successors of each root.

| Move of a | Left, b=0 | Left, b=1 | Right, b=0 | Right, b=1 |
|---|---:|---:|---:|---:|
| 0 | 1 | 0 | 1 | 0 |
| 1 | 1 | 0 | 0 | 1 |

Relate the roots and all pairs of absorbing states with equal labels. For A = {a}, every row offers both labels in both games. For each row on either side take any row on the other side. Each column reply there can be matched here by a column giving the same label. The absorbing states trivially match. This verifies the two printed row conditions. Yet ⟨⟨{b}⟩⟩X p is true only on the left. Exchanging the systems does not exchange the players.

Thus the fixed-A clauses alone do not justify preservation for both coalitions on these ATSs. This is a test of the stated definitions, without assuming an erratum or a particular intended repair. If a fragment mentions both coalitions, require move matching for both. In the repository, [MatchesMovesAt](../ATL/Model/Bisimulation.lean#L12) already quantifies over **every** coalition. This test leaves EQ-001 and EQ-002 intact. A pointwise invariant, a relation covering entire models and a characterization of a restricted positive fragment are three separate claims.

## Checked preservation statements

The [printed clauses on p. 16](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf#page=16) were checked visually. The [Lean test](../ATL/Model/FixedCoalitionTest.lean) verifies both indexed ATS clauses, atomic agreement, singleton intersections and absorption. The left column player chooses 0. On the right each proposed column is defeated by its opposite row. This is a response to each proposed move, without assuming that one opposing move defeats every column.

- [Transfer](../ATL/Model/CoalitionSimulation.lean#L66) uses a forward family F and a backward family B. Negation exchanges the two. A positive occurrence of a strategic operator requires membership in F, a negative one in B. This suffices for X, G and strong U without finite branching.
- [Positive inclusion](../ATL/Model/PositiveSimulation.lean#L118) takes B empty. On image-finite games inclusion is equivalent to one-way simulation for F. Negative literals remain available. The finite conjunction used in the converse preserves positive polarity.
- [Boolean agreement](../ATL/Model/CoalitionFamily.lean#L43) takes B = F. On image-finite games, agreement for Boolean next formulas over F already characterizes bisimilarity for F. The same relation characterizes agreement for the whole classical language restricted to F. Taking every coalition recovers the original definition.
- [Indexed ATS specializations](../ATL/Model/PositiveSimulation.lean#L133) use responses with complementary witnesses. Choose F containing only A to test the printed matching conditions. Choose F containing A and its complement to require both. This is a sufficient formulation for the restricted classical language. We make no claim about authorial intent, the entire path language, or a published correction.

## From preservation to relation testing

[AHKV98 pp. 8–9](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf#page=8) defines the pointed simulation problem for a supplied coalition. For q and r states, the proof of Theorem 3 starts with equal labels, deletes pairs that fail the move condition and allows at most qr strict rounds. [Theorem 8](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf#page=16) states the bisimilarity classification. The pair bound alone says nothing about the time to enumerate joint choices. In particular it would be circular to first expand a compact ATS into an exponential-size table and then quote polynomial time on that table.

[Coalition rounds](coalition-refinement.md#deletion-rounds) now cover one-way and two-way refinement for a chosen family, including a singleton for the printed clauses. [Comparison words](coalition-refinement.md#comparison-words) decide the pointed questions. The [physical clock](coalition-refinement.md#physical-decision-and-cap-separation) is polynomial at each fixed player cap. The separate [hardness argument](coalition-refinement.md#claim-games-for-both-comparisons) still needs a log-space writer.

## Reproducible checks

Run `lake build`, then `lake env lean checks/CoalitionMatrices.lean` and `lake env lean checks/Arrival.lean`. The [matrix regression](../checks/CoalitionMatrices.lean) enumerates 16 valuations with no repetitions. Of 256 ordered pairs, 70 match rows in both directions. Four lose the complementary next property from left to right and four gain it. The count concerns this exact two-by-two shape. The general theorems use independent proofs. The earlier [finite checks](review-checks.md) remain available.

The [binary interface](listed-ats.md#binary-source) distinguishes field errors from failed intersections. Its [growth example](listed-ats.md#growth-with-redundant-choices) admits a one-state alternating-bisimilar model even as the table of profiles grows exponentially.

The [refined reader](listed-ats.md#source-traversal) counts completed directories even when syntax validation rejects the query. The [mask comparison](listed-ats.md#why-change-the-mask-reader) isolates repeated suffix traversal from profile enumeration.

[Local reading costs](listed-ats.md#local-reader-work) extend the traversal report with prefix and staging events. Exact list counts distinguish a truncated index from a complete out-of-range code, while both lead to rejection.

[Index arithmetic](listed-ats.md#index-arithmetic) gives a bounded accumulator, an equivalent register acceptance test and a digit budget for all complete indices. [Header preparation](listed-ats.md#unary-header-preparation) supplies binary domains and widths from the unary signature. [Directory access](listed-ats.md#directory-access) covers flat addresses and the probe count for supplied requests. [Instrumented compilers](listed-ats.md#compiler-lookup-schedules) generate their own request sequences. [Explicit profile traversal](listed-ats.md#explicit-profile-traversal) preserves these requests and counts action-list reads. The [separate model machine](listed-ats.md#reverse-model-machine) charges physical access without generating these reports.
