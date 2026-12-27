# ATS predecessor certificates and the three-literal construction

27 December 2026 · [Binary ATS decisions](atl27-01.md) · [MC-011 in the catalogue](../THEOREM_CATALOGUE.md) · [Verification](../sessions/20261226T215514-5ea62b46.md) · [Translations](atl26-03.md) · [Handoff](../ESTADO.md#next-block)

## Which states really are possible?

[LMO08](../BIBLIOGRAPHY.md#lmo08), Definition 2.3, requires each **complete** profile to have a singleton intersection. Section 2.3 defines possible successors by completion. Algorithm 2 in the proof of Proposition 3.8 prints an inclusion test on the sets chosen by the coalition. Reading that intersection over the entire carrier can retain states which no opponent response permits.

Take two states and two players. At either state the menus have one proposal each.

| Player | Only proposal | In coalition |
|---|---|---|
| 0 | $\{0,1\}$ | Yes |
| 1 | $\{0\}$ | No |

Let the target set be $\{0\}$. Every full intersection is exactly $\{0\}$. Player zero guarantees the target. Yet the set chosen by player zero includes $1$, so the literal inclusion fails. The [Lean example](../ATL/Encoding/ListedRaw.lean) is valid and reduced. It checks the predecessor, an ATL next formula at initial state 1, and the answer of the existing compiled checker. [Executable tests](../checks/ListedRaw.lean) check the same input.

This is a distinction between the raw set operation and the intended successor test. If the intersection is implicitly restricted to possible next locations, the example gives the intended answer. The finding does not refute the NP classification.

## The exact repair

Fix a state $s$, a coalition $C$ and a proposal $m$ for its members. Write $I_m$ for the intersection of the chosen sets. Let $D_s$ be the intersection over **all** players of the union of each player's menu. Then

$$
\mathrm{Next}(s,C,m)=I_m\cap D_s.
$$

A complete profile implies membership in every union. Conversely, for a location in the right-hand side, keep the coalition's choices and choose one containing proposal independently for each opponent. The singleton law gives that location as the result. This proof works in [IndexedATS](../ATL/Model/ATSPredecessor.lean) without a finiteness assumption.

* **raw_sound** proves that accepting the raw inclusion is safe.
* **raw_exact** characterizes its completeness at a fixed state and coalition for all targets. Every move $m$ must admit some move $n$ whose raw intersection is contained in the actual responses to $m$. Requiring the same witness would be stronger.
* **raw_all** characterizes completeness for all coalitions and all targets. It is equivalent to $D_s$ being the entire carrier. Necessity follows by choosing the empty coalition and the actual successor set as the target.

## A bounded binary witness

The input promises a valid listed ATS. The verifier works directly on one typed row, supplied with indexed Boolean masks for the coalition and target. The **certificate** is an arbitrary list of bits. The certificate parser and row scans have explicit charges. The verifier never constructs the table of full profiles.

1. Supply one zero-based position per player in player order. Encode $i$ as $i$ ones followed by a zero. A nonmember can use a legal padding position.
2. [Decode exactly](../ATL/Encoding/ListedCertWord.lean) and [check legality](../ATL/Encoding/ListedCertificate.lean). Missing terminators, too few fields, trailing bits and out-of-range positions fail. An invalid position cannot make the possible response set vacuous.
3. For each state, [test](../ATL/Encoding/ListedCertTest.lean) membership in the selected proposal of every coalition member and in at least one proposal of every opponent. Opponents remain free to choose. Demand the target bit whenever all tests succeed.
4. [Transfer](../ATL/Encoding/ListedCertCorrect.lean) the test to actual move outcomes. A semantic winning proposal extends to legal padding by availability. An accepting word supplies the winning choices in the other direction.

Let $k$ be the player count, $q$ the state count, $W_s$ the number of listed memberships at the row and $l$ the length of the supplied word. [Certificate.binary](../ATL/Encoding/ListedCertBinary.lean) bounds a positive witness by $W_s$ bits. For any supplied word the charge is at most

$$
5l+6k+5+(k+1)((18W_s+13)q+13W_s+7).
$$

The factor $k+1$ allows sequential reads from the decoded list. For a reduced input of set size $N$ in Definition 2.3, [Certificate.small and cubic](../ATL/Encoding/ListedCertSize.lean) give a witness of at most $N$ bits and an indexed cost of at most $48(N+1)^3$ for every word of that length or shorter. [Regressions](../checks/ListedCertBinary.lean) include a genuine choice, the empty coalition, the grand coalition, ignored opponent choices and malformed words. The validity promise remains important. Recognizing arbitrary ATS encodings and simulating these operations on a machine require separate analysis.

## The reduction from three-literal clauses

[ATSClauses](../ATL/Complexity/ATSClauses.lean) formalizes the semantic reduction in the second part of the proof of Proposition 3.8. Use $m$ variables and $n>0$ clauses with three indexed literals each. The players are the variables and one challenger. The coalition includes exactly the variables. Each variable chooses one Boolean value for all occurrences. The challenger chooses a clause.

The locations are the root and eight Boolean triples per clause. A triple stores assignment bits at the three positions. Complementing the three bits gives the sign pattern of the clause falsified by that assignment. The label is true precisely when the assignment makes at least one original literal true. The variable proposals force every bit that refers to that variable, including repeated positions. Inconsistent triples are unreachable. Exactly one triple remains in the selected clause. All non-root states loop.

The coalition can force the marked set in one step precisely when the instance is satisfiable. Both the predecessor and the one-atom next formula have this equivalence. The proof allows repeated variables and opposite signs. [Tests](../checks/ATSClauses.lean) include a contradictory pair of clauses and a tautology with repeated variables.

[ATSClauseLists](../ATL/Complexity/ATSClauseLists.lean) enumerates the locations and moves and proves exact membership in each proposal. [ATSClauseSize](../ATL/Complexity/ATSClauseSize.lean) materializes the labelled rows and bounds their storage in named units by

$$
(8n+1)(2+(m+1)(1+(n+2)(8n+2))).
$$

This bound includes repeated indices for self-loops. It bounds a list representation in which a state name occupies one unit. It gives no running time for a binary writer.

## Numbered and binary results

The [numbered candidate](../sessions/20261226T215514-5ea62b46.md#numbered-candidate) passed the [complete checks](../sessions/20261226T231518-8d20de40.md). It supplies ordinal equivalences, numbered proposals, transfer of every predecessor query and truth at the root.

The construction handles a binary variable count with arbitrarily many unused names. Each occurrence uses its variable's first position in a list of $3n$ occurrences. The assignment extends over unused names, and repeated occurrences at either sign refer to the same position. The compact game uses $3n+1$ players. For $q=8n+1$ and $t=q(2+(3n+1)(1+(n+2)(8n+2)))$, the verified bound for the complete target word is

$$
q+2+t(5+q)+(2+q)+(q+3+(3n+1)+4).
$$

It includes the label and query, both repeated and unique proposals and all headers. Decoding gives the promised valid system, which can retain duplicate proposals. The reduction does not need to validate an arbitrary input by inspecting every complete profile.

[Binary.canonical_clock](../ATL/Complexity/ATSClauseExact.lean) connects this exact word to an input consisting of triples with binary variable names. [One step in both directions](atl27-01.md#one-step-in-both-directions) records the costs, validity convention and the quadratic bound for full listed representations. [The next comparison](../ESTADO.md#next-block) concerns machine implementations.
