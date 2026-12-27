# Flat and single-variable satisfiability

[Catalogue SAT-021–027](../THEOREM_CATALOGUE.md#satisfiability-validity-and-reductions) · [Signature conventions](../SCOPE.md#agent-conventions-for-satisfiability)

**Status.** [ATL27-06](atl27-06.md) proves SAT-021, SAT-026 and SAT-027. [ATL27-07](atl27-07.md) proves SAT-022 and SAT-023 with single polynomial writers. [ATL27-08](atl27-08.md) checks both claims with arbitrary menus and binary variable names, including a [same-format writer](../ATL/Complexity/SparseRuns.lean).

## Flat formulas already using only X

[GV14](../BIBLIOGRAPHY.md#gv14) takes tight signatures, X, U and R, and treats G as derived. In its flat fragment, the temporal operands are propositional. Proposition 5.4 and the note following the proof use X alone. Theorem 5.7(iv) gives the matching upper bound in the larger flat grammar.

[Flat.package](../ATL/Satisfiability/FlatBoundary.lean) gives an explicit boundary for the construction below. Write n, r and t for the block lengths, with k=r+t. On a propositional matrix B the translation has B.nodeCount + 10n + 13k + 19 nodes, and tight satisfiability is equivalent to truth of the sentence together with k>0. The [examples](../checks/FlatBlocks.lean) include a true sentence with k=0. Padding or positive source widths are necessary before applying an unrestricted hardness claim.

Here is the lower-bound argument with the quantifier dependencies exposed. Start with a Boolean sentence $\exists x\,\forall y\,\exists z\, B(x,y,z)$ over three disjoint blocks. Use a distinct atom for each variable. Give each variable v of y and z a player $a_v$. Write Y for the y players, $X_C$ for strategic next and AX for $X_\emptyset$. Require the conjunction of

$$
\bigwedge_{u\in x}(AX\,u\lor AX\,\neg u),
\qquad
\bigwedge_{v\in y\cup z}(X_{\{a_v\}}v\land X_{\{a_v\}}\neg v),
\qquad
\neg X_Y\neg B.
$$

All named players appear in singleton modalities, so tight support is exactly the intended set. Vacuous quantified blocks can be padded with unused quantified variables before the reduction to ensure a positive signature.

- From a true sentence, fix the outer witness in every successor. Let players independently choose the values of y and z. Make the resulting valuations absorbing. Each y choice has a z completion satisfying B, so the y coalition cannot force its negation.
- From a satisfying game, seriality and the AX disjunctions determine a common outer assignment. For any requested y valuation combine its singleton forcing moves. This requires disjoint player ownership. Failure of $X_Y\neg B$ gives a full compatible profile satisfying B. Read the z values there. They may depend on y.

The model can be exponentially large. The reduction outputs only the formula, with polynomially many bits even for explicit masks. For the upper bound, the X fragment is literally included. For flat original ATL replace each $G_C P$ by $\langle\!\langle C\rangle\!\rangle(\bot\,R\,P)$, using a contradiction over an existing atom as needed. This changes neither nesting depth nor player support. Thus **tight satisfiability is Σ₃ᴾ-complete both for flat X alone and for flat original ATL**, under the source convention of variable agent count. This conclusion does not establish hardness for a fixed number of players. An encoded proof must specify the treatment of empty support.

## One letter for the hardness reduction

[RS19 Thm. 5.2](../BIBLIOGRAPHY.md#rs19) uses one-letter CTL satisfiability (Thm. 3.11) and the empty/grand-coalition embedding. The preprint separately states an equisatisfiable translation of full ATL (Thm. 5.6). The former needs only the CTL reduction. The latter must handle genuine intermediate coalitions.

The following **project adaptation** gives a direct one-letter route for the [finite serial AX and AG source](reduction-sources.md#finite-serial-ctl-satisfiability) of SAT-011. It avoids translating arbitrary strategic formulas. The construction is at the graph level. EX is the abbreviation ¬AX¬.

For source letters $p_1,\ldots,p_n$ with $n\ge1$, let b be the only target letter. Define

$$
H=b\land EX\,b,\qquad
D_0=b\land\neg H,\qquad
D_{i+1}=\neg b\land AX\,D_i .
$$

Read H as “real state”. Replace $p_i$ by $EX\,D_i$, commute with Booleans and set

$$
T(AX\,f)=AX(H\to T(f)),\qquad
T(AG\,f)=AG(H\to T(f)).
$$

Ask for

$$
H\ \land\ AG((H\to EX\,H)\land(\neg H\to AX\,\neg H))\ \land\ T(f).
$$

**Forward.** Give every original state b. Preserve all original edges. For each true $p_i$, add an edge to a chain of i states where b is false. Next comes a single b state followed by a permanently false sink. All new states have one successor. Seriality ensures H at all original states. H fails everywhere else, including at the isolated b of the chain. The entrance satisfies $D_i$ and no other positive index, since the first b is exactly i steps away. No original successor satisfies a positive index. This gives the intended valuation, and the graph is still finite and serial.

**Backward.** Retain just the reachable H states and the edges between them. The first global implication gives seriality. By the second, once a path leaves H it can never return. Thus the retained states reachable from a real state are exactly the real states reachable from it in the target. Define each source atom by the target truth of $EX\,D_i$ before removing any vertices. Induction now works for guarded AX and AG, even under negation. An arbitrary satisfying target need not have the canonical chains. The argument uses only the truth of their tests.

After dense renaming of occurring atoms, n is at most the formula length. Each test has linear length in its index and the other clauses copy each translated operand once. Tree length is at most quadratic. Implementing EX by Boolean duality keeps the output in the AX, AG fragment. Applying [SAT-025](reduction-sources.md#one-translation-for-four-signature-conventions) uses only the empty coalition apart from optional support padding, which reuses b. Hence the same paper lower-bound route works for fixed, supplied, tight and general signatures. Membership must be inherited separately for each convention.

[Marker.correct](../ATL/Complexity/MarkerCorrect.lean) shares one countdown across all original vertices. The graph has q+p+2 vertices for q original states and p declared atoms. The false sink is index zero, the terminal true state is index one and the zero-based source atom i starts at index i+2. The [polynomial writer](../ATL/Complexity/MarkerTimed.lean) sends malformed and off-fragment words to a fixed malformed output. [Single.transferOne](../ATL/Complexity/MarkerTransferOne.lean) establishes the next reduction for each fixed positive player count. The other signature conventions in the preceding paragraph are outside this one-letter result.

## A separate test for full ATL

The attachment argument of [RS19 §5](https://arxiv.org/pdf/1810.09142#page=15) is abbreviated. Two details require proofs before formal reuse.

1. In a deterministic CGS a complete profile has exactly one successor. A gadget with several graph successors needs a legal distribution of profiles over those successors. Several different gadgets at the same state cannot all be reached by one identical extra profile.
2. If a translation requires every outcome of the empty coalition to stay marked, any newly reachable unmarked branch violates that requirement. In particular at the root of a game with such a branch, the unguarded original objective ⟨⟨∅⟩⟩G ⊤ holds, whereas requiring G of the marker along every path fails. The graph restriction above cannot simply discard parts of a simultaneous action table.

These are checks on a possible reconstruction of the preprint. They do not refute the theorem or ascribe the same proof to the journal article. To isolate SAT-023 from those issues, the following alternative uses time positions to encode atoms. The [Lean proof](atl27-07.md#sat-023) implements this alternative independently of the graph construction.

[Guard.contrast](../ATL/Satisfiability/SingleGuard.lean) now proves a stronger obstruction for the specific classical ATL test in item 2. If a marker requires a successor satisfying p and allowing a further step into permanent ¬p, then the empty coalition cannot force that marker globally. This holds regardless of how many distinct action profiles are supplied. See [the scope of the test](atl27-08.md#a-limit-of-the-attachment-argument).

### Fixed-length blocks

The argument below gives the initial mathematical design. See the [implemented form](atl27-07.md#boundaries-and-labels) for the exact syntax, size bounds and two binary interfaces.

With n occurring atoms set $d=2n+3$. Use one letter b again and a fresh definition $H=b\land AX\,b$. A canonical block has b true at offsets 0 and 1, false at every positive even offset, and the value of $p_i$ at offset $2i+1$ for $1\le i\le n$. The last offset is false. In a forward witness expand each state into such a block with forced intermediate transitions. The last state has the original action table and leads to the first position of the next block. Precisely the first positions satisfy H.

Conjoin the following condition at the root to the translated formula. Powers mean repeated application of X with the same indicated coalition.

$$
H \land AG\left(H\to
  \left(AX^d H\land\bigwedge_{1\le j<d}AX^j\neg H\right)\right).
$$

Here AX and AG are empty-coalition modalities. At reachable block boundaries the translation is

| Source | Target |
|---|---|
| Atom $p_i$ | $AX^{2i+1}b$ |
| Boolean operators | Apply the same connective to translated operands |
| $X_C f$ | $X_C^d T(f)$ |
| $G_C f$ | $G_C(H\to T(f))$ |
| $\langle\!\langle C\rangle\!\rangle(f\,U\,g)$ | $\langle\!\langle C\rangle\!\rangle((H\to T(f))\,U\,(H\land T(g)))$ |

Only the structural condition uses the quadratic list of offsets. Each recursive clause copies each operand once. Tree length is polynomial, including explicit masks for a fixed player signature. Any constants can be expressed using b. Extra modalities use the empty coalition, so no additional agent is named. This construction may increase strategic depth.

### Decoding an arbitrary satisfying game

Take as states all reachable H positions. Starting at such a state, every possible d-step play reaches another H position and has no H in between. Define one local action of an agent to be a **plan for d rounds** assigning a legal move to each feasible nonempty state history from that boundary of lengths 1 through d. Plans are finite and nonempty in a finite CGS. Evaluating a complete profile of plans produces a unique endpoint. Label each decoded state with $p_i$ according to the truth of $AX^{2i+1}b$ there. No uniformity of internal labels beyond this definition is required.

For any endpoint set Y, the decoded predecessor for C agrees at boundaries with d iterations of the original predecessor for C on Y. A coalition plan fixes the first proposal and a continuation for every observed next state. Conversely, combine witnesses for the remaining rounds separately for each next state. Profiles reaching the same observed state require only one such continuation because the remaining objective is the same. Every compatible finite play can be realized by outsider plans, filling unused histories arbitrarily. This proves the equality by finite induction.

For G and U, use the [greatest](../ATL/Game/Always.lean) and [least](../ATL/Game/Until.lean) fixed points. On interior positions the guarded G test is true and the guarded U target is false while its guard is true. Both one-step operators therefore reduce to the predecessor there. Let F be the translated one-step operator, K the decoded one and R restriction to H states. Unrolling d times gives

$$
R(F^d(Y))=K(R(Y))
$$

for every region Y in the reachable game. Iterate from the full region for G or the empty region for U. On finite states the iterations stabilize, so sampling every d steps gives exactly the decoded extremal fixed point. Together with the X calculation this proves the structural induction on formulas. For the canonical forward expansion, decoding recovers the original labels and moves up to forced components. For the reverse direction, the decoded model itself witnesses satisfiability.

The potentially large plan sets are semantic witnesses. The formula transformer need never enumerate them. To extend this finite argument to arbitrary state spaces, first justify the [finite-model transfer](../ATL/Completeness/FiniteModel.lean#L43) for the indexed signature and atom convention on each side. The [finite diagnostics](review-checks.md) test selected cases only. The [plan predecessor](../ATL/Satisfiability/BlockPlans.lean), [fixed-point transfer](../ATL/Satisfiability/BlockWindow.lean) and [physical writer](../ATL/Complexity/BlockEndpoint.lean) are proved. The implementation nests the frame checks, guards every recursive output by H and keeps the full state carrier in the inverse. Only frame states enter the transfer relation. This yields the same boundary conditions with a linear frame and contiguous prefix fragments.
