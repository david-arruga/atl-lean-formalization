# Local coalition power and ATL validity

[REP-001–003](../THEOREM_CATALOGUE.md#models-and-alternative-presentations) · [Sources](../BIBLIOGRAPHY.md) · [Finite checks](fourth-review-checks.md)

**Status.** Blocks 1171–1175 verify REP-001–003 and REP-007–008. The [boundary checks](../checks/Effectivity.lean) include an unattained outcome and an infinite playable frame with no local game. Action types in the representation theorem may be infinite.

| Statement | Lean evidence |
|---|---|
| Five laws and true playability | [Effectivity](../ATL/Model/Effectivity.lean) packages the laws and proves the equivalences between complete minimal core, principal filter and crown under playability. |
| Exact representation | [PowerRepresentation](../ATL/Model/PowerRepresentation.lean) proves both implications for players indexed by Fin n with n positive. |
| Infinite obstruction | [CofinitePower](../ATL/Model/CofinitePower.lean) uses tails and unbounded subsets of the naturals. |
| Temporal principles | [PlayableModel](../ATL/Model/PlayableModel.lean) proves localization, both guarded schemes and agreement with induced game truth. |
| Validity | [PlayableValidity](../ATL/Model/PlayableValidity.lean) checks every derivation rule and transfers validity and single-formula satisfiability. |

## Three different statements

| Question | Answer under the assumptions below |
|---|---|
| Which powers arise from a game at a given state? | The induced effectivity function is truly playable. |
| Can every playable function be represented exactly on the same outcome set? | Yes for finite outcome sets. On arbitrary sets the empty coalition must have a principal filter. |
| Does ordinary playability give more counterexamples to original ATL theorems? | No. For the indexed positive finite signatures of the completeness theorem, an abstract counterexample entails a finite CGS counterexample, possibly in a different model. |

Fix a finite nonempty player set N and a nonempty outcome set S. For each coalition A, E(A) is a family of subsets of S. Membership of X means that A can ensure an outcome in X. At a game state s use the [controllable predecessor](../ATL/Game/Basic.lean) with the order “some proposal by A, then every compatible completion”. This is α-effectivity.

[Pauly's dissertation](../BIBLIOGRAPHY.md#p01) requires upward closure in Def. 2.17, before the four conditions of strong playability in Def. 2.25. [GJT13 Def. 3](../BIBLIOGRAPHY.md#gjt13) groups all five together. Use the latter convention. For all coalitions, the empty outcome set is excluded, S is included, and supersets of enforceable sets are enforceable. The two remaining laws are

$$
S\setminus X\notin E(\varnothing)\ \Longrightarrow\ X\in E(N),
$$

$$
A\cap B=\varnothing,\ X\in E(A),\ Y\in E(B)
\ \Longrightarrow\ X\cap Y\in E(A\cup B).
$$

The first is maximality for the grand coalition. Its converse follows by disjoint superadditivity with the empty coalition and exclusion of the empty outcome. Coalition monotonicity follows by adjoining the extra players with target S. The [concrete Lean laws](../ATL/Game/Coalition.lean) have the required polarity. In particular there is no assumption of determinacy for arbitrary opposing coalitions.

## Where the correction applies

[Pauly Thm. 2.27](https://eprints.illc.uva.nl/id/eprint/2029/1/DS-2001-10.text.pdf#page=44) and the representation statement used in [GJ04 Thm. 5](../BIBLIOGRAPHY.md#gj04) must be read with [GJT13 Prop. 4, Prop. 5, Prop. 6 and Thm. 1](../BIBLIOGRAPHY.md#gjt13). In any game, letting K be the set of actual outcomes of full profiles gives

$$
E(\varnothing)=\{X\subseteq S:K\subseteq X\},\qquad
E(N)=\{X\subseteq S:X\cap K\ne\varnothing\}.
$$

The first equality follows from [cpre_empty_iff](../ATL/Game/Basic.lean#L54). The second follows from the grand coalition's complete control of a profile. No surjectivity onto S is needed. The least member K of the filter is nonempty. For any playable function on finite S, take the intersection of all members of E(∅). The family is nonempty and finite, and closed under pairwise intersections by superadditivity with A = B = ∅. This supplies K.

For one player and S the natural numbers, let the empty coalition ensure exactly the cofinite sets and the player ensure exactly the infinite sets. Maximality holds because the complement of X fails to be cofinite precisely when X is infinite. Intersecting two cofinite sets gives a cofinite set and intersecting an infinite set with a cofinite set leaves it infinite. There are no two disjoint nonempty coalitions. The cofinite filter has no least member, since any cofinite set loses a point and remains cofinite. This is the obstruction in GJT13 Prop. 4. Finitely many players alone give no remedy.

## A direct construction for the converse

This project adaptation uses a single proposal per player and a tie-breaking vote. Its target is the corrected representation theorem. Suppose the five laws hold and E(∅) has least member K. Fix a numbering of the n players and a choice function on nonempty subsets of S.

- A player may pass or name a pair (C,X). Only entitled proposals with a nonempty coalition count. Each player also submits a residue modulo n and a preferred outcome in S.
- Honor such a proposal exactly when all members of C submit that pair. An outsider naming the same pair has no effect on unanimity. Distinct honored coalitions are disjoint, since one player cannot submit two pairs.
- Start with K and intersect the targets of the honored proposals. Call the result D. Finite superadditivity starting at the empty coalition makes D enforceable by the union of the honored coalitions, so D is nonempty.
- Sum the residues modulo n. Use the preferred outcome of the selected player if it lies in D, and otherwise apply the choice function to D.

**Every prescribed power is realized.** For nonempty C all its members can submit the same (C,X). Every resulting D lies inside X. For the empty coalition every output lies in K and hence in every prescribed target.

**There are no extra powers.** Fix X outside E(C). For C = N, maximality gives the complement of X in E(∅), so all outputs avoid X. Otherwise fix any moves by C. Have all outsiders pass. The honored proposals are now internal to C, so D belongs to E(C) by coalition monotonicity. Upward closure implies there is a point in D outside X. One outsider can adjust its residue to select itself and name that point. The residue and preferred outcome cannot change which proposals are honored. This defeats the proposed guarantee even for C = ∅.

For finite outcomes the action sets in this construction are finite. For arbitrary outcomes they may be infinite. Even a single player with every nonempty subset of an infinite S enforceable needs infinitely many actions, since every singleton must occur. The general converse uses a game form with unrestricted nonempty action types. It is implemented as a game with identical menus and outcome function at every state. The proof uses classical choice and does not enumerate a finite encoding. No efficiency claim is made for this construction.

## Validity without exact representation

[GJ04 §2, Prop. 18 and Thm. 19](../BIBLIOGRAPHY.md#gj04) compare satisfaction and validities. [GJT13 Remark 2](https://home.ipipan.waw.pl/w.jamroga/papers/trulyplayable12jaamas.pdf#page=20) proposes proving soundness on playable models and using completeness for games. Here is the full argument for the [repository calculus](../ATL/Deduction/Calculus.lean), including its two guarded induction schemes.

On a state space S let each s carry a playable function Eₛ on S. Write $C_A(X)=\{s:X\in E_s(A)\}$. Interpret X by this operator, and use the following extremal fixed points on the full powerset.

$$
G_A(P)=\nu Y.\ P\cap C_A(Y),\qquad
U_A(P,Q)=\mu Y.\ Q\cup(P\cap C_A(Y)).
$$

Upward closure gives monotonicity, so the fixed points exist. On effectivity models induced by games these definitions agree with [strategic safety](../ATL/Game/Always.lean) and [strong until](../ATL/Game/Until.lean), by their extremal characterizations and induction on formulas.

### The localization lemma

The concrete [soundness proof](../ATL/Deduction/Soundness.lean) uses ordinary graph reachability for the empty coalition. An abstract playable model need not offer a least successor set. Instead let $I=G_\emptyset(B)$ for the premise region B of a guarded scheme. Then $I\subseteq B$ and $I\subseteq C_\emptyset(I)$. Superadditivity implies

$$
I\cap C_A(X)\subseteq C_A(I\cap X).
$$

Thus, at states in I, a target can be restricted to I without losing enforceability. Also, if $I\subseteq Y$, then $I\subseteq G_\emptyset(Y)$ by coinduction. Neither fact needs an underlying edge relation.

**Greatest-fixed-point scheme.** Let B express $\theta\to(P\land X_A\theta)$, writing θ also for its truth set. At every state in $I\cap\theta$, P holds and A can force θ. Localization makes $I\cap\theta$ postfixed for safety. It is contained in $G_A(P)$. Consequently I is contained in the empty-coalition G of $\theta\to G_A(P)$, exactly the guarded conclusion.

**Least-fixed-point scheme.** Let $F(Y)=Q\cup(P\cap C_A(Y))$ and let B express $F(\theta)\to\theta$. Set $J=(S\setminus I)\cup\theta$. Inside I, enforceability of J implies enforceability of $I\cap J=I\cap\theta$, hence of θ. Therefore $I\cap F(J)\subseteq I\cap F(\theta)\subseteq\theta$. Outside I every state already belongs to J. This proves $F(J)\subseteq J$, whence $\mu F\subseteq J$. Thus I is contained in the empty-coalition G of $U_A(P,Q)\to\theta$.

**Remaining cases.** The one-step axioms are the playability laws, next monotonicity is upward closure, the unfolding axioms follow by fixed-point equality, and necessitation uses $G_\emptyset(S)=S$. Classical tautologies and modus ponens have their usual pointwise interpretation. This covers all constructors of Derivable.

### Concluding the comparison

Fix indexed finite player and atom signatures, at least one player and an available base atom. If a formula holds in every finite CGS, [finiteValid_iff_derivable](../ATL/Completeness/FiniteModel.lean) gives a derivation. The preceding argument gives truth in every playable model, including infinite ones. In the reverse direction every finite CGS induces a playable model with matching truth. The same inclusions sandwich truly playable models between the two classes. By negation the corresponding single-formula satisfiability problems have the same yes instances.

This uses neither exact representation of all playable functions nor a compactness argument. It does not assert strong completeness from arbitrary premises. The finite completeness theorem retains its original hypotheses. The separate transfer result quantifies over abstract carriers in Type.
