# REP-004 · Which features of the presentation control the clock?

24 December 2026 · Phase I · [R24-01 matrix](rep004-acceptance.md) · [Existing comparisons](rep004-correspondence.md) · [R24-02 evidence](../sessions/20261224T134310-585dad4c.md)

**Verdict.** Retain Partial for the source attribution. Both numbered translations meet the degrees under the positive, playable, bounded-signature conventions in the matrix. The [cost criteria](../ATL/Encoding/ListedProjectCriteria.lean) decide what remains to check on a proposed class of presentations for the existing literal translators. A failure of one translator does not rule out a different translation. No endpoint, menu or physical instruction has changed.

## Reading the source a second time

| Location in [LMO08](https://arxiv.org/pdf/0804.2435) | Test against the candidate | Disposition |
|---|---|---|
| [2.1–2.3 and §2.3](https://arxiv.org/pdf/0804.2435#page=3) | Local natural names need only preserve the menu bijection and all legal completions. A set of sets has neither an order nor multiplicity. For a coalition, restrict to actual successors with compatible player choices. | Numbered legal profiles and reduced enumerations work. A sparse-name parser, sorting pass or arbitrary listing without a length charge does not follow. Serial menus and positive counts remain explicit. |
| [3.2, proof on p. 7](https://arxiv.org/pdf/0804.2435#page=7) | The binary example prices target identifiers for a single predecessor query. Equal arities of at least two also imply exponential profile count in the player count at that location. | Neither the restriction on arities nor a coordinate field in every transition is imposed on all models by Definition 2.2. |
| [4.1 and 4.2(3–4)](https://arxiv.org/pdf/0804.2435#page=18) | The opponent's outcome is quantified **after** the matching move. Same players, label equality, both directions, one nonempty relation covering both carriers. The text requires an algorithm of each degree without prescribing tapes, the price of labels, or a particular equivalent model. | [Full.comparison](../ATL/Encoding/ListedProjectExpandComparison.lean) gives a reduced, valid frame with global coverage and related starts. [Model.comparison](../ATL/Encoding/ListedProjectComparison.lean) gives the ordinary explicit table with the same states via equality. A particular action ordering is irrelevant once enumerated consistently. |
| [p. 19](https://arxiv.org/pdf/0804.2435#page=19) | Clause (4) is among the cases passed over briefly. The guard example develops (6). The optimality comment concerns complexity assumptions. | Direct enumeration of joint proposals followed by unique intersection is enough for (4). No lower bound on every output size is used. |
| [p. 20](https://arxiv.org/pdf/0804.2435#page=20) | Copy per incoming profile, with choices at the destination interpreted using the new profile. A missing predecessor may remove a whole equivalence class. One state with m looping actions gives m² explicit memberships even before adding starts. | Retain the [coverage repair and finer-estimate objection](rep004-acceptance.md#objections-to-stronger-readings). The displayed O(q²·size(Edg)) estimate fails for literal enumeration under unit entries. The cubic existence claim survives this objection. |

Definition 4.1 asks for label equality and common players. The Lean statements use a common atom type as well. A translator can retain exactly the input alphabet. Its price remains a separate question. Equality of labels in the proofs is pointwise on the entire alphabet, with no restriction to atoms in a query. An arbitrary start on a nonempty numbered source can be forgotten when taking the unpointed result. The promise includes the initial presentation, including its start field.

## Four readings that must stay separate

Here k counts players, p atoms, q CGS states and m complete legal profiles summed over rows. Put H=q+m, B=H+k+p, N equal to bare input bits. For ATS inputs let S be states plus the total cardinality of distinct moves in each state/player menu, L the actual model bits and M all member occurrences.

| Convention | CGS → ATS | ATS → explicit CGS |
|---|---|---|
| Fixed upper bounds on k,p | Literal, cubic in H by Full.comparison. The constant depends only on the two upper bounds. | Valid reduced sets, at most 2^(7(S+p)+18) by Model.comparison. S already covers players. |
| Charged variable signature | Literal in at most 1232(B+km)³ by [Full.uniform](../ATL/Encoding/ListedProjectExpandUniform.lean). With activity somewhere for each player, [Full.active](../ATL/Encoding/ListedProjectExpandActive.lean) gives 1232(2N)³. The [distributed counterfamily](../checks/Rep004Acceptance.lean) rules out replacing N by H in general. | At most 2^(7(r+M+p)+18) for r states by [Model.power](../ATL/Encoding/ListedProjectComparison.lean). For reduced inputs even p≤2^(cS) with a fixed positive c suffices for 2^O(S). |
| Actual bits and sharing | [Compiler.comparison](../ATL/Encoding/ArrivalCommonRadixCompilerComparison.lean) gives 3130N³ on a promised prefix, complete shared word and preserved suffix. Reading the output from the head towards the left and restoring the table are specified. No literal printing at this price. | [Model.onBits](../ATL/Encoding/ListedProjectTotal.lean) takes an actual listed frame, at most 384·2^⌊L/4⌋·L³. A shared dictionary would first need an appropriate interface and a charged conversion. |
| Unrestricted free signature | [Free players](../ATL/Encoding/SignaturePlayers.lean) obstruct any bound on extensional size by H. [Free labels](../ATL/Encoding/SignatureBoundary.lean) obstruct any bound on self-contained binary output by structural counts alone. | The label argument also applies to S. This does not preclude a model with external label access. Such an interface would need a separate justification. |

## Literal forward cost

All names below are in ATL.Encoding.Listed.Wire.Pull.Project. For g let d = Bare.table g. For every reference i in [keysOf d](../ATL/Encoding/ListedProjectExpandTable.lean) count all bits of the dictionary rows through i **inclusive**, plus indexWidth(q) per visited row. Sum those costs over references, with multiplicity, to obtain V = Expand.Full.prefixTotal g. This input statistic uses the fixed order and projected destination keys. It does not simulate the machine.

[Expand.Full.prefix_bounds and cubic_iff](../ATL/Encoding/ListedProjectCriteria.lean) give

* 2V ≤ T ≤ 936B³ + 48V.
* Fix any family and size Z. If one constant a satisfies B≤aZ throughout, then a uniform T≤cZ³ exists **iff** a uniform V≤dZ³ exists. One can take c=936a³+48d for sufficiency.

At Z=N take a=1 without any activity or signature condition. [Bare.size](../ATL/Encoding/ArrivalBareInterface.lean) and [inputBits](../ATL/Encoding/ArrivalBareGame.lean) give B≤N. The [checked specialization](../sessions/20261224T134310-585dad4c.md#priceprobeslean) therefore reduces the literal cubic bit question exactly to V=O(N³) on the proposed family. That test can fail. The separate compact compiler has no such premise.

Each [lookup](../ATL/Encoding/ListedProjectExpandLookup.lean) restores the scanned prefix. Its fee is between the proposed count and 24 times that count by [walk_le](../ATL/Encoding/ListedProjectExpandPrices.lean), positive widths and nonempty prefixes. The two physical pulses per stack step give the factors 2 and 48. Setup and the [first stage](../ATL/Encoding/ArrivalGateModel.lean) are included. This refines the sufficient Full.priced test when only a few references scan the long rows. [Full.no_uniform_cube](../ATL/Encoding/ListedProjectExpandSeparation.lean) separately handles the bare diagonal without activity. There is no need to reason through a query-bearing word for that clock obstruction.

### Same word lengths, different cubic behavior

Take n≥2 players, one atom, a marked state and an unmarked sink. At the marked state player zero has n choices, everyone else one. Every profile leads to the sink. Each player at the sink has one action. Start at the marked state. Compare the two numberings. H=n+3, B=2n+4 and N=7n+9 in both. Let W=indexWidth(H). From [Pipe.scale](../ATL/Encoding/ListedProjectBound.lean) and [Forward.weight](../ATL/Encoding/ArrivalMass.lean) the dictionary row lengths are

* h=5n−1+n²(1+W) for the marked state, with 2n−1 proposals and n² memberships.
* l=1+3n+n(1+W) for the sink, with n proposals and n memberships.

There is one reference to the marked state and n+2 to the sink, including the two start copies. The literal frame has n+H+4+W+h+(n+2)l bits in either order. The key width is one.

| First row | V | Consequence for this fixed algorithm |
|---|---|---|
| Marked | h+1+(n+2)(h+l+2) | V≥n³W, so neither H nor N gives a uniform cubic clock. |
| Sink | (n+2)(l+1)+(l+h+2) | V=O(n²W), hence cubic in both measures. |

This derivation is a hand count using the proved criterion. The table contrasts two given inputs. No free reordering pass is assumed. The literal output length alone misses this obstruction. The compact clock and the theorem about existence of a translation remain intact.

## Literal reverse cost

Write Eᵢ for the product of the listed menu lengths in row i. This counts joint positions, even when different positions have the same support. The following are arithmetic statements about Reader.time. For **valid** inputs [Reader.first](../ATL/Encoding/ListedProjectAnswer.lean) connects this number with first halt. No successful run on malformed words is asserted.

* [Model.entries_floor](../ATL/Encoding/ListedProjectCriteria.lean) gives Eᵢ≤T for every row. Each [Resolve group](../ATL/Encoding/ListedProjectGroups.lean) costs at least one step. Also T≥3L+2 by definition.
* [Model.frame_bound](../ATL/Encoding/ListedProjectCriteria.lean) gives T≤2^(9+b+3a) if L≤2^a and all Eᵢ≤2^b. This applies [Model.subtotal](../ATL/Encoding/ListedProjectTotal.lean) directly to the real frame.
* [Model.exponential_iff](../ATL/Encoding/ListedProjectCriteria.lean) fixes a family and a positive measure Z. The condition ∃c ∀x in the family, T(x)≤2^(cZ(x)) is equivalent to ∃d ∀x in the family, L(x)≤2^(dZ(x)) and ∀i, Eᵢ(x)≤2^(dZ(x)). The forward implication keeps c. The backward implication can take c=9+4d.

For the [specialization to actual frames](../sessions/20261224T134310-585dad4c.md#priceprobeslean), take Z=S after Model.attach. The dummy query adds no field to the counted frame. The numerical criterion holds for arbitrary presented frames. To identify the time with the correct first halt for the translation, keep the validity hypothesis of Model.comparison.

With Z=S this is a **linear exponent**, a specific sufficient interpretation of exponential time. For a polynomial exponent use Z=S^j with a fixed positive j and then quantify over j. Failure at j=1 alone cannot exclude every polynomial exponent.

### Repeating the same proposals

One state, one true atom, n positive players. Every proposal is the singleton containing that state. All frames are valid. At a fixed n and t≥1 present exactly nt proposals. Spread them evenly, t per agent, or give the first agent nt−n+1 proposals and each other agent one. In either case S=n+1, M=nt and L=2n+7+4nt by [Model.bits](../ATL/Encoding/ListedProjectUnits.lean). The reduced ATS is identical.

| Distribution | E | At t=n | At t=2^n |
|---|---|---|---|
| Concentrated | nt−n+1 | Polynomial | Single exponential with linear exponent |
| Even | t^n | n^n | 2^(n²) |

At t=2^n the same input length, occurrence count, labels and extensional size give different answers to the linear-exponent test. At t=n even polynomial length alone fails to imply 2^O(S) for this clock. Neither comparison is an objection to the reduced presentation. Conversely a redundant member may be listed an exponential number of times in a single proposal without creating any additional profiles. If there is no bound at all on repetitions, already [one repeated member](../ATL/Encoding/ListedSetRepetition.lean) defeats the reading term at fixed S. No cost for deduplication can be inferred from its semantic correctness.

## Decision

The new criteria settle two questions about actual scheduled costs. They leave the source's unspecified prices intact. To revisit attribution, supply independent evidence for a presentation, its domain, the cost of any initial conversion, what can be accessed externally and the kind of output required. Then use the relevant comparison above. Do not spend another implementation block on REP-004 solely because a coefficient or a normal form can be varied.
