# From a pointed explicit CGS to a binary ATS

[REP-004](../THEOREM_CATALOGUE.md#models-and-alternative-presentations) · [Semantic construction](model-representations.md#cgs-to-ats-with-coverage-of-every-state) · [Converse](listed-ats.md) · [Checks](../checks/ArrivalWire.lean)

For the literal model and the source comparison, see [materializing every row](#materializing-every-row) and [comparison with LMO08](#comparison-with-lmo08). For the shared endpoints, see [model and word interfaces](#model-and-word-interfaces) and [model size and time](#model-size-and-time). Earlier sections describe the separate intermediate writers and the costs included at each stage.

## Sharing singleton proposals

The first executable boundary for a physical compaction pass is
[RowPass](../ATL/Encoding/ArrivalCommonPass.lean). It reads one row through
the ordinary row codec, preserves an arbitrary unread suffix and prepends
the corresponding `Common.field` bytes to an arbitrary output prefix. Its
exact trace includes the case with no singleton menu: the common target list
is empty and every player slot is copied unchanged.
The selected branch is also explicit: `find?` supplies a menu of length one,
that proposal becomes the common target list, and every singleton slot is a
local reference while every other slot is copied. This is a semantic
row-pass specification, not yet a physical tape clock; rewinds and copies
still have to be implemented and charged before composing it with
`Bare.comparison`.

`RowPass.exact_list` composes that boundary over the actual concatenated
ordinary row words. It preserves the final suffix and records that repeated
prepending leaves the compact rows in reverse order above the old output.
Consequently a physical dictionary pass must also restore forward order and
charge that reversal; the theorem does not hide it in a functional append.

The [ordinary dictionary](../ATL/Encoding/ArrivalBareComparison.lean) shares a source row among its arrivals. [Common.compress](../ATL/Encoding/ArrivalCommon.lean) also shares one list **inside** that row. The encoder takes the dictionary alone. It picks the first one-action player, if present, and saves that proposal as the common list. With no such player the common list is empty. A zero outer list length in a player's slot refers to the common list. Every other slot contains its original menu. In particular, a menu containing an empty proposal has outer length one.

For one action, every joint profile passes the action filter. Its destination is the numbered hit for that exact profile. Two profiles still have different identifiers when they lead to the same underlying state. This proves equality in enumeration order, which permits replacing the entire dictionary function. [Exact reconstruction and coverage](../ATL/Encoding/ArrivalCommon.lean#L113) apply to tables produced from games. They preserve labels, all player positions, both directions of state coverage, the initial pair, validity and reduction. Arbitrary listed rows with unrelated one-action proposals need not round-trip.

Write k for the number of players, p for the number of atoms, q for source states, m for the total number of profiles, u = q + m and w = indexWidth(u). At source state s write D for its profile count and a for the number of players with at least two actions **there**. [The row identities](../ATL/Encoding/ArrivalCommonMass.lean) give the following counts.

| Row at s | Stored memberships | Local references | Original row memberships |
|---|---:|---:|---:|
| All menus singleton | D | k | kD |
| Mixed | (a+1)D | k−a | kD |
| No singleton | kD | 0 | kD |

Let M be the sum of stored memberships over the q dictionary rows and I the number of inline proposals. The [wire length](../ATL/Encoding/ArrivalCommonWire.lean#L103) in bits is

    k + p + u + q + 4 + w + u·indexWidth(q) + q·(p + 1 + k) + 2I + M·(1 + w).

The k terminators per row already include the one-bit local references. The u fixed-width dictionary keys are a separate charge. Reading returns exactly the caller's suffix and restoring the decoded table recovers the original dictionary. Parsing a compressed table alone gives no semantic guarantee about an arbitrary input.

For N ordinary query-free input bits, [the budget](../ATL/Encoding/ArrivalCommonBudget.lean) gives at most N references of each kind, I ≤ M and M ≤ (w+1)m. Indeed 2^a ≤ D bounds local activity even if most players never vary. The word uses at most (10 + w + (w+1)(w+3))N bits, hence at most 19N² + 13N. With v = indexWidth(N), [the sharper bound](../ATL/Encoding/ArrivalCommonSharp.lean) is 19Nv². For arbitrarily large N the output has at least Nv²/256 bits. In this family one player has one action and n others have two. There are 2^n profiles at one looping state, one reference and (n+1)·2^n stored memberships.

[The diagonal comparison](../ATL/Encoding/ArrivalCommonComparison.lean) gives a different stress test. With r ≥ 2 players and r choices for just one player, the compact dictionary stores 2r memberships and r−1 references. The ordinary dictionary stores r² memberships. The literal listed model stores (r+1)r². Its actual writer retains the previous conditional cubic bound and its obstruction without activity. These compact estimates concern the specific encoded output. A physical time bound for constructing it still requires a machine proof. [Executable checks](../checks/ArrivalCommon.lean) compare restored bytes and counts.

### Comparing the stored words

On the one-state diagonal let r be the number of players. Player zero has r actions, all with the same underlying successor. Every other player has one action. Each number below is a length in bits, including the headers and excluding the query. These are concrete outputs of the encoders.

| r | Input | Local references and dictionary | Dictionary only | Literal listed frame |
|---:|---:|---:|---:|---:|
| 2 | 16 | 36 | 37 | 74 |
| 4 | 26 | 69 | 106 | 431 |
| 8 | 46 | 142 | 395 | 3,256 |

For r = 8 the local dictionary stores 16 memberships, 7 local references and 9 state keys. The ordinary dictionary stores 64 memberships, and literal expansion stores 576. Compare this with [the mixed family](../ATL/Encoding/ArrivalCommonSharp.lean), where there is only one one-action player and local sharing saves just one bit per dictionary row.

```lean
import ATL.Encoding.ArrivalCommonSharp
open ATL.Encoding ATL.Encoding.Listed ATL.Encoding.Listed.Forward
open ATL.Encoding.Listed.Wire.Pull.Project.Expand

#eval [1,3,7].map fun n =>
  let g := Full.exampleGame n
  let d := Common.compact g
  (Common.N g, (Common.encode d).length, (Bare.encode (Bare.table g)).length,
    (result (Bare.table g)).length)
```

## Materializing every row

[Full.comparison](../ATL/Encoding/ListedProjectExpandComparison.lean) takes the same ordinary input as [Bare.comparison](#model-and-word-interfaces). The first thirty work tapes build the dictionary. One control tick switches the roles of the output tape and a blank source tape in a second thirty-tape bank. This is a fixed permutation of tape names. No head moves across the word at that switch. The second bank uses two simultaneous ticks per stack step. The first stage stays idle during expansion.

The expander computes widths separately for the q dictionary keys and the u = q+m target states, where m counts complete profiles with multiplicity. It keeps the designated state and splits off exactly u references. For each reference it decrements a binary register once per row. Borrow from zero identifies the row to emit. A scan preserves the label vector and listed menus, discards the auxiliary arities and archives the visited bits. Rewinding restores the dictionary even on a hit in the last row. The [cost proof](../ATL/Encoding/ListedProjectExpandPrices.lean) allows 21D+24u² stack steps per reference for a D-bit dictionary. Under k ≤ K and p ≤ P the [dictionary bound](../ATL/Encoding/ListedProjectExpandCubic.lean) gives D ≤ 5(K+P)u².

At first halt the entire listed frame is present, in increasing cell positions starting at one. Parsing consumes it exactly. The output is reduced, satisfies the singleton law and has a covering alternating bisimulation matching the start. Only model data occur on the tapes. The dictionary may be discarded. The theorem concerns well-formed models and does not price checking arbitrary words.

## Comparison with LMO08

[Definitions 2.1–2.3](https://arxiv.org/pdf/0804.2435#page=3) and [Theorem 4.2(3–4)](https://arxiv.org/pdf/0804.2435#page=18) use transition table size for explicit games and set memberships for ATSs. They do not fix a binary layout for action coordinates or a separate alphabet charge. The following are physical time bounds for positive finite signatures and nonempty menus. The two endpoints match every state on each side under alternating bisimulation.

| Direction and convention | Upper bound in simultaneous ticks |
|---|---|
| Explicit to literal listed, k ≤ K players and p ≤ P atoms | [831(K+P+1)³+400(K+P)+1](../ATL/Encoding/ListedProjectExpandComparison.lean) times (q+m)³ |
| Same machine, supplied signature and each table entry charged for k coordinates plus one target | [1232](../ATL/Encoding/ListedProjectExpandUniform.lean) times (k+p+q+m+km)³ |
| Same machine, N ordinary input bits, every player has at least two actions somewhere | [1232](../ATL/Encoding/ListedProjectExpandActive.lean) times (2N)³ |
| Reduced listed to explicit, S states plus extensional memberships and p atoms | [2^(7(S+p)+18)](listed-ats.md#reverse-model-machine) |

The coordinate charge changes the size measure only. The reader does not receive a second coordinate array. Activity need not occur at the same state and actions need not have different effects. It ensures k times the target width fits within 8N. With an unbounded signature and no such premise, [Full.no_uniform_cube](../ATL/Encoding/ListedProjectExpandSeparation.lean) exceeds every cubic multiplier beyond every input threshold, in both literal output bits and elapsed ticks. This proof removes the query from both words. [Full.fixedSharp](../ATL/Encoding/ListedProjectExpandSeparation.lean) separately shows cubic growth for this schedule even with one player and one atom.

Thus both degrees are obtained for fixed signatures with ordinary explicit tables and reduced set presentations. The direct bound also admits a variable player interpretation charging all coordinates. We leave REP-004 partial for the unqualified size comparison. Counting just q+m leaves even the signature unbounded. The sharper q²m estimate on page 20 does not hold for this schedule. That schedule alone cannot rule out other translations. See [uniform signature obstructions](#uniform-signature-obstructions) for separate lower bounds. The [start copies](model-representations.md#cgs-to-ats-with-coverage-of-every-state) are needed to handle original states without incoming edges. The inverse proof uses direct enumeration of complete profiles.

## What is the input size?

[LMO08 Definitions 2.1–2.3](https://arxiv.org/pdf/0804.2435#page=3) allow singleton menus and define the explicit size using the size of the transition table. They do not specify a bit layout there. [Theorem 4.2(3)](https://arxiv.org/pdf/0804.2435#page=18) states a cubic translation. The proof on [page 20](https://arxiv.org/pdf/0804.2435#page=20) gives the more specific estimate $O(q^2 |Edg|)$ and keeps the players and atoms. The following distinctions are repository results.

Write $q$ for locations, $k$ for players, $D_s$ for complete profiles at state $s$, and $m=\sum_s D_s$ for table entries with multiplicity. For the [binary input](../ATL/Encoding/GameInput.lean), $N$ counts **all** bits including the positive signature headers, the initial index, labels, menus, transitions and query. [GameBounds.joint](../ATL/Encoding/GameBounds.lean) implies $k+q+m\le N$. A table charging one unit per profile need not pay for its coordinates.

| Convention | Checked consequence |
|---|---|
| Only $q+m$, varying $k$ | Even a one-state, one-profile game can have arbitrarily many players. Every valid listed ATS on that signature has extensional size at least its number of states plus $k$. |
| Fixed $k$ | Expanded memberships are at most $k(q+m)^2$. The full expanded binary output has at most $(6(k+1)+5)N^3$ bits. |
| Charge $k+q+m$ | At most $(k+q+m)^3$ expanded memberships. Each membership still needs an identifier in the ordinary listed format. |
| Share one row per original state | Exactly $km$ dictionary memberships. The entire self-contained shared word has at most $9N^3$ bits, uniformly in $k$. |

[ArrivalBudget](../ATL/Model/ArrivalBudget.lean) proves the mathematical counts. [ArrivalMass](../ATL/Encoding/ArrivalMass.lean) connects them to distinct move sets. Its signature lower bound applies even to another valid listed target because normalization preserves validity and charges at least one membership per player. An empty coalition remains legal.

## Two stress tests

1. Give player zero $m$ actions and each other player just one, with a single looping state. Each of the $m$ hits and the additional start has $km$ memberships. Setting $m=1$ leaves $q+m=2$ with unrestricted $k$. Setting $k=1$ leaves $m^2$ memberships on the hits alone. Thus fully expanding those hits costs more than any constant times $q^2m$ for some $m$, even without the coverage repair. Reusing the same row needs just $m$ dictionary memberships in the latter case.
2. Set $k=m=n+1$ on that loop with one atom and a fixed atomic query. The [diagonal family](../ATL/Encoding/ArrivalSeparation.lean) has $N=5n+15$ and at least $(n+1)^3 w(n+2)$ expanded bits, where $w(b)$ is the least positive bit width for $b$ identifiers. For every multiplier and every input threshold, Lean supplies a larger counterexample to a uniform cubic bound on this output. All menus are reduced. The factor comes from identifier width.

The first test separates the player convention from the cost of copying. The second rules out a bit-by-bit cubic writer for **this expanded word** with variable signature. Neither test quantifies over all possible equivalent structures or encodings. For example, on a one-state loop the many actions have identical observable effects. These tests alone cannot refute the existential translation theorem.

## What the writer returns

[GJ04 Proposition 16 and Example 10](https://home.ipipan.waw.pl/w.jamroga/papers/comparing04KRA.pdf#page=21) give a semantic precedent for retaining the original locations alongside incoming profiles. In their injective game, an incoming record takes the local game and labels of its destination. Here the two sorts are disjoint by construction. The identity references implement the original locations and the copied successor array implements the second clause. This explains why a dictionary indexed by original locations suffices. The citation supports the choice of carrier and local games. The binary format and its event bounds are separate contributions.

[Numbering](../ATL/Model/ArrivalNumber.lean) lists starts first, then hits by source state and canonical profile. The two inverse laws and absence of duplicate profiles justify using list positions as state identifiers. [Rows](../ATL/Encoding/ArrivalRows.lean) filter by a player's action and contain exactly the corresponding hit identifiers. Their intersections are singletons. Distinct actions yield disjoint nonempty sets. [Correctness](../ATL/Encoding/ArrivalCorrect.lean) matches each coalition before the opposing choices in both directions. The projection covers both carriers, preserves every original ATL formula and matches the designated start. The formula is copied unchanged.

- [Expanded](../ATL/Encoding/ArrivalWire.lean) emits the existing listed format. The reverse compiler and query checker recover the original Boolean answer.
- [Shared](../ATL/Encoding/ArrivalShared.lean) emits four positive headers for players, atoms, states and dictionary keys, the initial index, one key per state, the dictionary and the query. A row contains labels and ordinary listed menus over the **full target carrier**. References address the source-sized dictionary. A successful parse consumes the entire word. Parsing a general table is structural. Validity is proved for the writer's image.
- [Direct](../ATL/Encoding/ArrivalWriter.lean) computes the same shared word without searching for each hit. [Offsets](../ATL/Encoding/ArrivalOffset.lean) place a hit at $q+\sum_{t<s}D_t+\mathrm{rank}(j)$. The [scanner](../ATL/Encoding/ArrivalScan.lean) increments that address on every profile including misses. Its out-of-range fallback is unreachable on these scans. The reference array holds projected states in copy order. On every input, decoding and expanding a successful write recovers the exact listed value. A malformed CGS produces no output.

## What the counts buy

[Shared size](../ATL/Encoding/ArrivalSharedSize.lean) bounds the full word by $3N+2N^2+N^2(3+w(q+m))$. This pays for references, headers, labels and query. [Events](../ATL/Encoding/ArrivalEvents.lean) count $T=\sum_s D_s\sum_a d_s(a)$ action comparisons. Every row's menu counts fit the input, so $T\le Nm\le N^2$. Generating all suffix profiles once for references and once per proposal reserves at most $(k+1)(m+T)\le 2N^3$ profile cells.

These are separate estimates. For the direct writer they do not price decoding, repeated evaluation of dependent functions, action lookup, counter arithmetic, storage access, prefix sums, output construction or any particular machine. Multiplying the cubic reservation by another unbounded factor would lose the degree. Any final comparison must say whether the target allows row references and how the input charges players. The [converse](listed-ats.md#reverse-model-machine) has a separate machine proof.

## Validated slices

[ArrivalCachedWriter](../ATL/Encoding/ArrivalCachedWriter.lean) builds the canonical action lists once per source row. The same cache can supply the transition directory and every proposal. Position $a$ costs $a+1$ visited action cells on each profile, even on a miss. [ArrivalCachedCost](../ATL/Encoding/ArrivalCachedCost.lean) proves at most $(k+1)m$ generated profile cells and $kT$ such reads. These counts include the empty suffix in each generated product. This intermediate writer still calls the typed transition function.

[ArrivalSlices](../ATL/Encoding/ArrivalSlices.lean) runs GameCost validation first. The second pass is only specified on accepted inputs. It reads the positive headers and menus, keeps the label vectors, takes exactly $D_s w(q)$ successor bits per state and retains the query suffix unchanged. The target directory begins with the identity references for starts. Its remaining references are exactly the [successor slices](../ATL/Encoding/ArrivalReferenceBits.lean), including all repeated destinations. The references use width $w(q)$ while move members use $w(q+m)$. The [endpoint](../ATL/Encoding/ArrivalEndpoint.lean) proves that the writer preserves the shared bytes and the cached action-cell counts. Malformed input produces no output.

[ActionBits](../ATL/Encoding/ArrivalActionBits.lean) encodes each action index $j$ as $j$ ones and one zero. Thus a field fits the local menu size, and a complete profile fits the sum of those sizes. To test player $a$ against $i$, skip the first $a$ fields and compare until the first mismatch or terminator. The selected field consumes $1+\min(i,j)$ bits. [ArrivalBitEndpoint](../ATL/Encoding/ArrivalBitEndpoint.lean) bounds the total action payload written by $Nm$ and the number of bits inspected by $N$ times that payload. This avoids applying an extra maximum digit width to a cubic cell count.

The [regression](../checks/ArrivalSlices.lean) uses menus $(2,1),(1,3),(1,1)$, a nonzero start and a nested temporal query. The 729 transition tables vary the six hit references independently. Their common cache has 14 profile cells and 16 unary payload bits. All comparisons together visit 32 action cells or 39 unary bits. The two measurements refer to different implementations. The bit bound alone does not price the physical traversal between records, register management or parsing.

## Variable players with a nontrivial menu somewhere

Suppose each player has at least two available actions at **some** state. The witness may depend on the player. Write $c_s$ for the number of such players at state $s$ and $w=w(q+m)$. Then $2^{c_s}\le D_s$, so $k\le\sum_s c_s\le m-q$ and $k\le qw$. The [width argument](../ATL/Encoding/ArrivalActiveSize.lean) splits at $q=w$. For $w\le q$ the menu fields already pay for $kw\le kq\le N$. Otherwise $kw\le w^3\le 8(q+m)$. In both cases $kw\le 8N$. Substitution gives at most $24N^3$ bits in the [expanded word](../ATL/Encoding/ArrivalActiveCube.lean), uniformly over these games.

The rotating example has $q=k\ge 2$ and $m=2k$. Each state gives just its namesake player two actions. Those two actions have the same effect. This separates distributed participation from simultaneous participation and from semantic influence. The diagonal counterexample with $k>1$ has idle players. The condition above is sufficient. Neither the source definition nor the shared writer requires it.

## Serialized row cache

A [single counter](../ATL/Encoding/ArrivalTags.lean) starts at $q$ and emits one padded, big-endian tag for each complete profile. The last field represents $q+m-1$. The last increment reaches $q+m$ even if that needs an extra digit. The register grows, and that endpoint is never emitted. Including initialization, carry visits plus the population count of the final register equal $2(q+m)$. The [tagged writer](../ATL/Encoding/ArrivalTaggedEndpoint.lean) produces exactly $m w(q+m)$ tag bits.

For a row with $D$ profiles and $P$ unary action bits, store each profile as a unary length header, its payload and the tag of width $w=w(q+m)$. A [pass](../ATL/Encoding/ArrivalTape.lean) consumes the framed records and leaves any trailing word untouched. Charge the header once and each payload and tag twice for take and drop, even when the action mismatches. Charge the comparison prefix separately. The auxiliary scanner is specified on internally generated frames. External rejection is the responsibility of the validation pass.

| Quantity | Exact row charge | Bound across the game |
|---|---|---|
| Framed bits | $2P+D(1+w)$ | $4N^2$ |
| Traversal for all proposals | $(3P+D(1+2w))\sum_a d_s(a)$ | $6N^3$ |

The [all-word theorem](../ATL/Encoding/ArrivalTapeEndpoint.lean) bounds the sum of attempted validation fields, final action payload bits, unary inspections, tag bits, carry visits, framed bits, traversal and output length by $25(N+1)^3$. Some charges overlap. They reserve work for explicit intermediate copies. The theorem preserves the shared word exactly, including failure.

[Tag checks](../checks/ArrivalTags.lean) cover 2,211 intervals ending at or below 65, 60 larger boundary cases and 32 diagonal games. [Menu checks](../checks/ArrivalActive.lean) cover 32 rotating and 64 diagonal games. On the [729 tables](../checks/ArrivalTape.lean), $w=4$. The three rows write 20, 33 and 9 bits and incur 99, 216 and 30 traversal events. The 39 unary inspections are additional. The test also checks 256 scans with a nonempty trailing word and 32 diagonal games.

## Prepared translation

Use [Generate.write](../ATL/Encoding/ArrivalTranslation.lean) for the refined algorithm. The validator runs first. On accepted words the [second pass](../ATL/Encoding/ArrivalPrepare.lean) constructs every row's unary profiles in canonical order from the last player to the first. [Cut](../ATL/Encoding/ArrivalCut.lean) takes one field of width $w(q)$ for every complete profile. The same list supplies the number of hits and the [framed dictionary](../ATL/Encoding/ArrivalReuse.lean). This removes the menu product from the second pass. Validation is still separate.

**What succeeds.** For any input word, rejection is equivalent to failure of the original CGS decoder. For every successful output, decoding the shared word and expanding the rows gives exactly the listed construction. The ATS is valid. An alternating bisimulation covers both models and relates the two starts. The listed checker on the re-encoded expansion returns the original answer. The output has at most $9N^3$ bits. Running the checker or producing the expansion for a client lies outside the writer charge.

**What is charged.** The [preparation bound](../ATL/Encoding/ArrivalPreparationCost.lean) adds three quantities to the serialized scan budget.

| Additional reservation | Bound | Reason |
|---|---|---|
| Bits in all generated layers | $N^3$ | The zero action always exists. Its block contains a prefixed copy of every suffix. Each preceding layer therefore fits in the final payload, and there are at most $k$ nonempty levels per row. |
| Records across layers | $N^2$ | Each level has at most the final number of profiles. Include the empty suffix once per state. |
| Cutting successor fields | $3N$ | Allow take, drop and append on the consumed fields. Each validated destination bit occurs in one field. |

[Generate.combined](../ATL/Encoding/ArrivalPreparedEndpoint.lean) bounds the sum by $30(N+1)^3$ even on malformed inputs. The final payload is counted once in generation and again at the interface to tagging. The event expression reports charges, including the validation guard exactly once. Evaluating the expression in Lean is not a clock for the algorithm.

**Why degree three matters here.** Each complete unary profile has at least $k$ bits. At each location there are at least $k$ proposals. Every proposal scans all profiles, giving [at least $k^2m$ traversal events](../ATL/Encoding/ArrivalScanLower.lean). For arbitrarily large accepted inputs the sum is at least $N^3/15^3$ by the diagonal family. This lower bound concerns the implemented scan order. It does not apply to all writers or to the length of the shared word. Even a logarithmic overhead on every visit would exceed this degree on the family.

[Generation checks](../checks/ArrivalGenerate.lean) include 64 one-profile games. The final payload has $k$ bits while fully copying all layers costs $k(k+1)/2$ bits. The 81 four-player menus vary each arity from one to three. The split check uses all 127 words of length through six, widths zero through six and counts zero through eight, including truncated data. In the [three-state sweep](../checks/ArrivalTape.lean) the three new charges are 24 bits, 14 records and 36 bit visits. The final payload alone has 16 bits.

The missing-table test supplies one state, one atom, $k$ binary menus and no destinations or query. At $k=32,64,\ldots,4096$ the validator rejects after 12 through 19 attempted fields and the writer reports zero generated records. The largest header and menu prefix occupies 16,391 bits and purports to describe $2^{4096}$ profiles. This checks early rejection. It gives no running time for reading a field.

**From events to machine steps.** The [restoring scan](#restoring-scan) below implements the returns between proposals. The [continuous directory pass](#continuous-directory-execution) includes profile generation, binary addresses, proposal execution and row boundaries. Validation, initial capacity and register preparation and final serialization remain open. The [LMO08](../BIBLIOGRAPHY.md#lmo08) comparison must distinguish a dictionary from materialized memberships. The reverse execution obligation remains separate.

## Reproduction

From the repository root, use the pinned toolchain and the [standard checks](audit-2026-12-13.md#reproduction). For the additional dependency walk and the focused regressions, run the following after building.

```sh
set -e
lake env lean checks/KernelDependencies.lean
mkdir -p .lake/build/lib/lean/checks
for test in Arrival ArrivalWire ArrivalSlices ArrivalTags ArrivalActive ArrivalTape ArrivalGenerate ArrivalHead ArrivalMenu ArrivalStack ArrivalPhysical ArrivalLayer ArrivalTicket ArrivalRowMachine ArrivalFeed ArrivalCensus ArrivalPrime ArrivalPrefix ArrivalEngine ArrivalMeasure ArrivalGate \
            ListedSets ListedProfiles ListedATS ListedShort ListedPick ListedRequests ListedRadix ListedStateDigits
do
  lake env lean -o ".lake/build/lib/lean/checks/$test.olean" "checks/$test.lean"
  lake env leanchecker -v "checks.$test"
done
```

See the [verification record](../PROGRESS.md#model-and-word-interfaces) for the corresponding whole-project checks. The finite checks exercise concrete encoders, comparisons and failure paths. The bounds and agreement on arbitrary words follow from the Lean proofs.

## Restoring scan

[Head.step](../ATL/Encoding/ArrivalHeadMachine.lean) reads an internally generated cache with two stacks. The right stack starts with the first bit on top. A forward move transfers a bit to the left stack. An empty right stack at a record boundary starts the rewind, which returns every bit to the right stack. Labels and the menu sizes are outside the cache. An arbitrary output stack may already be present.

Each natural number in this control is a unary stack of marks. Branching uses a top bit or an emptiness test. One transition may operate on several distinct stacks, with at most one push or pop per stack. For each payload bit, the scanner consumes one length mark. To find the selected coordinate it transfers a player mark on each terminator until the player counter is empty. It then compares unary action digits, transferring at most one action mark per digit. The first decision remains unchanged over the rest of the payload. This matters when an early mismatch is followed by fields that would match if the comparison restarted. Only transferred marks have to be restored. An arbitrarily large index on a short record does not entail clearing its entire unary representation.

For a record with payload length L, tag width w and d transferred query marks, [one cycle](../ATL/Encoding/ArrivalHeadFrame.lean) takes exactly 2L + 2w + d + 4 ticks, with d ≤ L. Rewinding costs one further tick per framed bit. Two endpoint ticks cover the turn and completion, even on an empty cache. [Head.first](../ATL/Encoding/ArrivalHeadFinish.lean) proves no earlier completion. [Head.actual](../ATL/Encoding/ArrivalHeadProbe.lean) proves that a generated nonempty row needs at most seven times its previous traversal charge. The tag stack in reverse order and the hit count encode the earlier selection. A tag of width zero in the [edge checks](../checks/ArrivalHead.lean) illustrates why the count matters.

This is a fixed local stack control for a prepared cache. Initialization, menu dispatch, physical construction of the cache and conversion to other machine conventions require separate proofs. The internal reader may assume well-framed input. The external writer must reject malformed games before generating profiles.

## Menu execution

[MenuControl.step](../ATL/Encoding/ArrivalMenuControl.lean) reads the original unary menu fields after the row labels. On each one it writes one and saves a pending action mark. On the zero it writes the terminator and starts dispatching the pending actions. The query contains the current player and a zero-based action. The inner control restores them on every return. A pair of stacks turns the reversed hit bits back into emission order. The hit counter supplies the header before the tags. At the end of each group the control removes all action marks and advances the player. A prefix already on the output stack is preserved. The last emitted bit is on top.

For each nonempty framed cache let P denote Tape.passed on that cache and C its bit length. Let d be the sum of the menu sizes in the row. The [first completion](../ATL/Encoding/ArrivalMenuTime.lean) takes at least dP and at most 17dP+1 local transitions. The upper bound includes all returns, reversals, output bits, menu headers, dispatches and counter resets. The lower bound already follows from the per-proposal traversals. The row does not need the final number of hits in advance.

The [simulation budget](../ATL/Encoding/ArrivalMenuClock.lean) of 34dC+1 can be computed without selecting any tags. The two inputs suffice since d is the number of ones in the original menu fields and C ≤ P ≤ 2C. Simulation stops at the done test. [MenuControl.report](../ATL/Encoding/ArrivalMenuWriter.lean) returns the shared word and the sum of these budgets, at most 204N³+N. [MenuControl.ticks](../ATL/Encoding/ArrivalMenuAggregate.lean) sums the first-completion times instead. They total at most 102N³+N and reach at least N³/3375 on the diagonal. Both sums vanish on malformed external input because validation precedes all row calls.

The [writer theorem](../ATL/Encoding/ArrivalMenuTranslation.lean) connects this implementation to the same global bisimulation and Boolean query. The caller still prepares each frame, the width and the output prefix including labels. The sums exclude caller computation, fuel arithmetic, the final reversal of the directory, validation and the rest of the output. The [menu regression](../checks/ArrivalMenu.lean) checks both the exact halt and its preceding step and compares the output to the earlier writer. Its artificial two-hit case also exercises a zero-hit proposal, which a complete profile enumeration for a legal local action would never produce.

## Binary stacks and tapes

[Stack.rule](../ATL/Encoding/ArrivalStackRule.lean) receives a control with thirteen phases and an optional Boolean, plus fifteen top symbols. Each top is empty, zero or one. Each stack may hold, pop or push one bit. These types fix the observations and commands independently of the size of the game. The two sides of the cache, input, pending action count, width and spent width, player and action and their spent marks, payload length, reversed hits, reordered hits, hit count and output account for all fifteen stacks.

The [simulation](../ATL/Encoding/ArrivalStackSimulation.lean) preserves every transition of the menu controller. The initialized row has only the menu input, cache, width and existing output. At first completion the cache and width are restored, the player counter gives the number of players, the output includes the entire row and all other stacks are empty. The simulation also handles malformed internal frames, where the private fault mode leaves arbitrary scratch. [Stack.write](../ATL/Encoding/ArrivalStackWriter.lean) uses the concrete rule and recovers the exact shared word.

The [tape implementation](../ATL/Encoding/ArrivalStackTape.lean) places each stack above a blank at index zero with the head on top. A pop blanks the current cell before moving left. A push moves right, then writes. A hold or empty pop needs no motion. All heads act simultaneously. The [first phase](../ATL/Encoding/ArrivalStackParallel.lean) reads only the current cells. The finite control retains the pending commands for the second tick. A pending write cannot signal completion. One row therefore takes exactly twice its local stack time through the [first physical halt](../ATL/Encoding/ArrivalStackTicks.lean), even when the last operation is a push.

[Physical.execution](../ATL/Encoding/ArrivalStackBatch.lean) gives a batch of such calls that threads the directory output. [Physical.measured](../ATL/Encoding/ArrivalStackUnique.lean) shows that the batch fixes the output and the sum of the first halts. With N input bits this sum is at most 204N³+2N. Each call starts after the caller has supplied the menu and framed cache, initialized the width and appended the labels. The batch relation charges only the fifteen-tape calls. Setup between calls, validation, final serialization and the reverse direction remain separate. The model uses the [decision machine](../ATL/Complexity/Machine.lean) motion offsets on independent tapes. No simulation at the same degree on one tape is inferred.

The [stack regression](../checks/ArrivalStack.lean) includes all caches up to six bits at four widths, 36 generated rows and 16 complete games. The [physical regression](../checks/ArrivalPhysical.lean) checks four operations on all 255 words up to seven bits, then compares the last live phase and the complete final control and tape windows on twelve rows. The universal proofs concern the whole tape, including the blank exterior.

## Unary profile generation

[Layer.rule](../ATL/Encoding/ArrivalLayerControl.lean) reads only the unary menu stack. Reversal puts the last player's delimiter on top. The initial suffix is one record with empty payload, so its stack contains a single zero. Each action in ascending order prefixes its unary code to every suffix. For a suffix of length L and action i, the new header has L+i+1 ones and a delimiter. The machine writes the extra i+1 ones before copying the old header, then the code for i and the old payload. The counter transfers needed to preserve i are included. Each action rewinds the old layer. The control explicitly erases the old layer and turns the new one around before processing the previous player.

[Layer.generated](../ATL/Encoding/ArrivalLayerProduct.lean) gives exactly the canonical action order with empty scratch. The [cost proof](../ATL/Encoding/ArrivalLayerCost.lean) uses two positivity facts. A generated suffix layer always contains a record, and a legal menu always has an action. Thus writing the new layer can pay for both the action dispatches and erasure of the previous layer. A bound by fifteen times the new layer length covers one complete extension. Summing over all intermediate layers and rows gives [30N³+15N²+3N](../ATL/Encoding/ArrivalLayerBound.lean) local transitions including menu reversal and termination. [Layer.first](../ATL/Encoding/ArrivalLayerHalt.lean) rules out an earlier halt. [Local.simulation](../ATL/Encoding/ArrivalLocalController.lean) realizes each step in two tape ticks. Here the local program has fourteen phases.

The [regression](../checks/ArrivalLayer.lean) uses three nested loops as a separate oracle. It also compares games of two through eleven players where a single player has as many actions as there are players and all others have one. Assigning the large menu to the last player increases the intermediate work in every tested pair while preserving the number and total length of the final records. This finite comparison motivates the layer sum. It is not a general strict-order theorem.

## Binary tag construction

[Ticket.rule](../ATL/Encoding/ArrivalTicketControl.lean) appends the current identifier to each unary record. The register starts in big-endian order with leading zeros. Each digit is copied to the output and pushed onto a temporary stack. Returning from the low digit performs binary increment. Even when the carry stops early, the high digits have to be transferred back. For L payload bits and width w, [one record](../ATL/Encoding/ArrivalTicketFrame.lean) takes exactly 2L+2w+4 local transitions before the final sweep. Returning the output takes one tick per framed bit plus two endpoint tests. [Ticket.aggregate](../ATL/Encoding/ArrivalTicketBound.lean) bounds the sum by 20N²+2N.

The [invariant](../ATL/Encoding/ArrivalTicketValue.lean) requires the correct value at all times and the prescribed length at each live address. At exclusive capacity u equal to a power of two, the last increment may require one additional bit. There is no field for u. The [checks](../checks/ArrivalTicket.lean) construct expected tags independently using bit tests, compare the final register and examine the step immediately before completion. They include empty streams, empty payloads and private truncation.

[Ticket.writeWord](../ATL/Encoding/ArrivalTicketWriter.lean) calls the generator on the raw menu fields, then the tagger and the binary stack menu writer. It carries the actual register between calls. It uses Slices.parse for validated cuts, so the caller still uses menu products and initializes the width and register. [Ticket.success](../ATL/Encoding/ArrivalTicketTranslation.lean) gives the shared translation with its global alternating bisimulation and Boolean query, and a cubic bound on the sum of first halts. That sum omits the copying and setup between routines.

## Integrated row execution

[RowMachine.rule](../ATL/Encoding/ArrivalRowControl.lean) starts with one copy each of the labels and menu bits. Five extra stacks hold the labels, growing output, current address, unary width and menu copy. The control writes the labels onto the output, reverses and duplicates the menu, generates profiles, adds addresses, emits the menu groups and erases the entire cache and player count. [Wiring](../ATL/Encoding/ArrivalRowBank.lean) changes which top symbols and commands a subroutine sees. This never relocates a word. In particular the cache remains on the same right stack. A call leaves only the updated address, width and output.

For p labels, k players, s input menu bits and C framed cache bits, the [extra cost](../ATL/Encoding/ArrivalRowAccounting.lean) over the three separate calls is exactly p+2s+k+C+8 local transitions. The sum of first halts is at most 132N³+39N²+17N. [RowMachine.physical](../ATL/Encoding/ArrivalRowTicks.lean) doubles each first halt on twenty simultaneous tapes. The [budget theorem](../ATL/Encoding/ArrivalRowWriter.lean) returns the shared word with exactly the unused fuel on valid inputs and fails below the threshold. Invalid words always fail. The [tests](../checks/ArrivalRowMachine.lean) include a failure with just one transition missing and compare final tape windows with nonempty output prefixes.

This driver still obtains a fresh label and menu input for every row. It does not price the slice parser, the initial register, concatenation of the remaining fields or a conversion to one tape.

## Continuous directory execution

[Feed.rule](../ATL/Encoding/ArrivalFeedControl.lean) adds ten stacks to the twenty of the row machine. Two contain the unconsumed input and the accumulated destination references. The other eight hold unary counts for remaining rows, label width, players, original state width, transferred marks, product, temporary product and accumulated copies. All tests read only top symbols. Only the finite control selects a command for each stack.

The [entry theorem](../ATL/Encoding/ArrivalFeedInput.lean) starts at the actual suffix after the three signature fields and initial state identifier of a valid CGS word. The caller supplies the signature, both widths and the padded address q. There is one copy of the input segment and no list of row boundaries. In particular a player with one action still contributes a unary mark and a delimiter.

The control consumes p labels directly into the directory output. It seeds a unary product with the width of an original state. For every one in a menu it adds a copy of the current product. At the delimiter it erases the old product and installs the accumulated copies. [The resulting count](../ATL/Encoding/ArrivalFeedMenus.lean) is exactly the number of destination bits, including repetitions. The menu bits end up in reverse order. Copy the destinations, then [enter the row control](../ATL/Encoding/ArrivalFeedInvoke.lean) just after the label and menu reversal steps. The width used for new addresses is independent of the width just used to find the destinations.

[Feed.batch](../ATL/Encoding/ArrivalFeedDirectory.lean) proves that the two stacks hold the references for incoming profiles and the dictionary in reverse emission order. The query suffix remains on the original input stack. The final address has value q+m including at powers of two. This execution invokes each row without an external reset. The last row returns to the same boundary state as every other row, followed by one empty test.

For N input bits, the sum of all destination lengths is at most N. At each player the new product covers both the old product and the number of actions, since all arities and the original width are positive. Thus the [unary work](../ATL/Encoding/ArrivalFeedCost.lean) per player fits eleven times the final destination length of that row. The [full passage](../ATL/Encoding/ArrivalFeedBound.lean) takes at most 132N³+50N²+32N+1 local transitions. [Feed.physical](../ATL/Encoding/ArrivalFeedTicks.lean) doubles the exact first halt on thirty simultaneous tapes with blank and two bit symbols. [Feed.sharp](../ATL/Encoding/ArrivalFeedTranslation.lean) retains the lower bound N³/3375 in local transitions on the diagonal, because every proposal still runs a full scan. This concerns the specific implementation.

The [regressions](../checks/ArrivalFeed.lean) compare 64 menu triples at four original widths to an independently computed product. They also compare both outputs, the final address and the untouched query, boundary ticks and physical tape windows. For the following separate Lean evaluations, take one looping state, one true label, the atomic query and m actions for player zero. Every other player has a singleton menu. Every run reached the target from its last live step and produced the same word as Shared.write. Tape ticks are twice Feed.time by the simulation. The output columns include the entire encoded words.

| Players k | Profiles m | Input bits | Shared bits | Expanded bits | Passage ticks |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 15 | 22 | 24 | 208 |
| 16 | 1 | 60 | 112 | 189 | 6,328 |
| 1 | 16 | 45 | 180 | 2,241 | 34,980 |
| 4 | 4 | 30 | 110 | 435 | 3,662 |
| 8 | 8 | 50 | 399 | 3,260 | 21,346 |
| 16 | 16 | 90 | 1,680 | 27,501 | 140,250 |

The first two rows keep states plus profiles equal to two. The next comparison fixes the player count at one and varies the number of copies. The last three rows belong to the [diagonal family](#two-stress-tests). All the actions in these examples have the same effect. Their serialization cost cannot establish a semantic lower bound for all possible translations.

[Feed.write](../ATL/Encoding/ArrivalFeedWriter.lean) agrees with Shared.write on every word. [Feed.success](../ATL/Encoding/ArrivalFeedTranslation.lean) gives the global alternating bisimulation, initial match, Boolean answer after expansion, size bound and first physical halt together. The external caller still uses Slices.parse to validate and compute capacity. It installs the initial stacks, builds the identity references for starts, joins the outputs and copies the query. These operations are outside the measured interval. The generic polynomial machine comparisons do not give a cubic bound for them. The following counting pass implements the capacity computation. The reverse translation remains a separate exponential-time obligation.

## Counting and restoring rows

[Census.rule](../ATL/Encoding/ArrivalCensusControl.lean) starts with the original row suffix, unary signature counts and the original state width. It sees neither the target capacity nor any row boundaries. At each row it counts one start and runs the existing menu multiplier with seed one. This produces the number of profiles. For each such profile it transfers exactly one state field to history and adds one hit. Two equal destinations still add two hits. The label and menu bits move to the same history stack as the destinations. The query stays below the consumed segment.

[Restoration](../ATL/Encoding/ArrivalCensusRestore.lean) reverses every transfer and returns the spent row marks. At [first completion](../ATL/Encoding/ArrivalCensusHalt.lean), only the capacity stack has changed on the original input bank. The count equals the number of states plus the number of table entries with multiplicity. For N input bits [the budget](../ATL/Encoding/ArrivalCensusBound.lean) is 11N²+17N+3 local steps. A positive menu product never shrinks and each entry occupies at least one bit. This pays for all intermediate products even with many singleton menus. On fifteen tapes each step takes two ticks.

[Census.write](../ATL/Encoding/ArrivalCensusWriter.lean) keeps the external validator and reads the header. It no longer needs Slices.parse to determine capacity. Its caller still supplies the original width, constructs a padded address and joins the output fields. The [checks](../checks/ArrivalCensus.lean) include the last original state as point, nonuniform row sizes, repeated identifiers and an artificial zero-width internal trace. Zero is outside the input width convention and the length estimate uses positivity.

## Widths and addresses

[Gauge](../ATL/Encoding/ArrivalGaugeControl.lean) processes a positive unary count n. It sets aside one mark and increments a minimal binary representation n−1 times. This gives the width required to encode identifiers below n, with the specified one-bit minimum. In particular eight states require three bits, while the natural number eight requires four. [The other mode](../ATL/Encoding/ArrivalGaugeHalt.lean) starts at a padded zero of width for u=q+m and counts up to q. Positivity of the profile count m ensures the result fits.

[Prime](../ATL/Encoding/ArrivalPrimePrepare.lean) computes the source width, counts profiles with restoration, computes the target width and prepares the address of the first hit. The final stack configuration directly initializes the directory control. The [first halt](../ATL/Encoding/ArrivalPrimeBound.lean) takes at most 19N²+31N+19 local steps, including the transfers between subroutines. Every step costs two physical ticks. The [two timed calls](../ATL/Encoding/ArrivalPrimeWriter.lean) together use at most 264N³+138N²+126N+40 ticks for N source bits. This sum excludes validation, header parsing and final assembly. The guarded writer agrees with Shared.write on all words. [Tests](../checks/ArrivalPrime.lean) compare the actual address bits with independent bit extraction at and around powers of two.

## Reading and writing the prefix

[Pilot](../ATL/Encoding/ArrivalPilotHalt.lean) reads the three headers, computes the source width, saves the point and stops with the row suffix on top. The first two headers already have the final form. The third supplies two unary counters. The first drives the count and directory. The second pays for the dictionary size header and enumeration of the original states. Reading takes at most the source width computation plus 2N+3 local steps.

[Preamble](../ATL/Encoding/ArrivalPreambleHalt.lean) uses the returned capacity and both widths. The point names the same start in a larger carrier, so it receives exactly the missing leading zeros. Each identity field addresses the original dictionary. Incrementing past the last identity can produce a carry at a power of two. The last register is erased in full. [First completion](../ATL/Encoding/ArrivalPreambleBound.lean) takes at most 2N²+10N+10 local steps. [The split](../ATL/Encoding/ArrivalPreambleJoin.lean) leaves the hit references, directory and query in that order. [Tests](../checks/ArrivalPrefix.lean) check this split and compare every identity and the widened point with direct bit extraction, including the last state as point.

## The complete validated run

[Engine.rule](../ATL/Encoding/ArrivalEngineControl.lean) connects all phases by changes of control. On entry the original word occupies one stack. The other 29 stacks are empty. The top is the first bit and a blank marks the bottom. Header reading has already computed the original width, so [counting resumes](../ATL/Encoding/ArrivalEngineSegment.lean) after that step. Once the [prefix](../ATL/Encoding/ArrivalEngineSetup.lean) is on the reference stack, the temporary registers in the core are free for directory generation.

[The directory](../ATL/Encoding/ArrivalEngineDirectory.lean) pushes hit references above that prefix. [Two reverse transfers](../ATL/Encoding/ArrivalEngineTransfer.lean) put the directory and then the references and prefix above the original query. The [first physical halt](../ATL/Encoding/ArrivalEngineTicks.lean) includes all preparation, return transitions and output transfers. It leaves the complete shared word on the input tape. Other tapes may retain counters. On a valid N-bit instance this takes at most 282N³+142N²+150N+76 simultaneous ticks. [The diagonal lower bound](../ATL/Encoding/ArrivalEngineHalt.lean) applies to the actual schedule.

[Engine.write](../ATL/Encoding/ArrivalEngineWriter.lean) first runs the external GameCost guard. It agrees with Shared.write on all words. [Engine.success](../ATL/Encoding/ArrivalEngineTranslation.lean) relates the actual tape to the expansion, global alternating bisimulation, initial match and Boolean answer. The timed interval excludes validation, expanding the dictionary and evaluating the query. [Regressions](../checks/ArrivalEngine.lean) check the physical head, every output bit, both adjacent blanks and the pending last commit.

## Model size and time

Let B=k+p+q+m, counting players, atoms, locations and all profiles with multiplicity. For positive local menus, [the sum of arities plus one](../ATL/Encoding/ArrivalMeasureUnits.lean) is at most the number of players plus the product. This pays for all menu delimiters and labels within the [4B² row bound](../ATL/Encoding/ArrivalMeasureRows.lean). Use the actual products again for generation and directory costs. The [last transfers](../ATL/Encoding/ArrivalMeasureTransfer.lean) cost the output length plus one minus the untouched query. The [physical first halt](../ATL/Encoding/ArrivalMeasureTime.lean) is at most 802B³. For k ≤ K and p ≤ P it is at most 802(K+P+1)³(q+m)³.

[One player and one state](../ATL/Encoding/ArrivalMeasureTriangle.lean) suffice for a matching order of growth. The m unary records have total payload m(m+1)/2. Each of m proposals traverses them all, forcing at least m³ local transitions for this schedule. [Measure.stress](../ATL/Encoding/ArrivalMeasureSeparation.lean) rules out any constant times q²m beyond any fixed threshold in m. Independently, with q=m=1, letting either k or p grow makes even the header time unbounded. [Tests](../checks/ArrivalMeasure.lean) also replace formulas with longer queries.

[LMO08 Theorem 4.2(3)](https://arxiv.org/pdf/0804.2435#page=18) asks for a cubic translation. The proof on page 20 uses a more specific estimate. The two are different claims. The profile-count interpretation of table size, uniformity in the signature, sharing and the choice of scan all matter. The lower bound concerns this algorithm. It does not exclude other alternating-bisimilar targets or faster implementations.

## Model and word interfaces

[Bare.comparison](../ATL/Encoding/ArrivalBareComparison.lean) is the model theorem. Its source is a finite pointed explicit game with positive player, atom and state counts, positive local menu sizes, a label vector per state and a total deterministic transition table. Every profile has an entry, including repeats. The input is [Bare.bits](../ATL/Encoding/ArrivalBareGame.lean). Neither that word nor [Bare.encode](../ATL/Encoding/ArrivalBareTable.lean) carries a query. An atom used to instantiate the existing semantic structures is internal to the proof. [Independence](../ATL/Encoding/ArrivalBareInterface.lean) holds for every choice of formula.

The [ordinary input](../ATL/Encoding/ArrivalGateModel.lean) starts at cell zero with increasing positions. Thirty work tapes start blank. A rightward sweep finds the end. Moving back puts the first input bit at the top of a stack, at a total cost of three simultaneous ticks per bit plus two. On the [first halt](../ATL/Encoding/ArrivalGateModelHalt.lean), read the output tape from its head to the left until blank. Each transition can read, write and move each head by at most one position. The model computation uses at most 831B³ ticks for B=k+p+q+m, including loading. At k ≤ K and p ≤ P the bound becomes 831(K+P+1)³(q+m)³. The output decoder recovers the whole table with empty remainder. Expansion gives a valid ATS with a global alternating bisimulation covering both carriers and matching the pointed states. Decoding and materializing the expansion are outside the bound. The [stack version](../ATL/Encoding/ArrivalBareTranslation.lean) also preserves any following suffix at the same first halt.

[Gate.complete](../ATL/Encoding/ArrivalGateWord.lean) addresses a different input contract. All words are allowed, and a valid one includes a query. The [restoring validator](../ATL/Complexity/WordValidator.lean) runs first on its own tape with its own finite work alphabet. Rejection costs one further tick and never enters the product pass. Success restores the input and head. Dispatch, [loading](../ATL/Encoding/ArrivalGateCopy.lean) and translation then take 1 + (3N+2) + 2·Engine.time ticks. The overall bound is 767(N+5)⁶, including validation. The flag means well-formedness. The actual tape agrees with Shared.write, including for a false query. [Regressions](../checks/ArrivalGate.lean) cover independent suffixes, both codecs, the final pending tick, physical output, rejection and a false query.

The model comparison supplies a conditional forward result for [LMO08 Theorem 4.2(3)](https://arxiv.org/pdf/0804.2435#page=18). Sharing a row across all its references changes storage relative to the extensional membership count in Definition 2.3. The source does not specify these tape layouts. Retain the output qualification and signature hypotheses in any final comparison. The [reverse translation](listed-ats.md#reverse-model-machine) has an exponential machine proof.

### Reproducing model tick counts

These are evaluations of the certified first-halt expression, including the input copy. They measure simultaneous tape ticks. They do not measure elapsed time on the host. For one player and one state, increasing the number of actions increases the number of complete profiles m. The final two columns instead keep q=m=1 and vary one signature component.

| n | Source bits, m=n | Shared model bits, m=n | Ticks, m=n | Ticks, k=n | Ticks, p=n |
|---:|---:|---:|---:|---:|---:|
| 1 | 11 | 18 | 481 | 481 | 481 |
| 4 | 17 | 46 | 1,991 | 1,246 | 547 |
| 16 | 41 | 176 | 36,435 | 7,366 | 811 |
| 64 | 137 | 786 | 1,505,851 | 80,806 | 1,867 |

```lean
import ATL.Encoding.ArrivalBareComparison
open ATL.Encoding ATL.Encoding.Listed ATL.Encoding.Listed.Forward

#eval [0,3,15,63].map fun j =>
  let x := Measure.one j
  (j+1, (Bare.source x).length, (Bare.result x).length, Gate.time x,
    Gate.time (Measure.single j 0), Gate.time (Measure.single 0 j))
```

## Uniform signature obstructions

[LMO08, Definitions 2.1–2.3 and Theorem 4.2](https://arxiv.org/pdf/0804.2435#page=4) count states and transition entries for explicit structures and states and set memberships for ATSs. Label agreement is required by bisimulation. The following results test what happens if one varies the signature while omitting its cost. Neither theorem assigns a machine model to the paper.

**Labels.** Fix any positive q, any proposed natural-valued bound f and p = f(2q)+1. Even allowing the decoder to depend on q and p, there are only 2^p − 1 binary words of length below p. Each decoded point carries just one p-bit label. [SignatureCounting](../ATL/Encoding/SignatureCounting.lean) supplies a missing label. [SignatureModels](../ATL/Encoding/SignatureModels.lean) puts that label at every state of two one-player models with q self-loops, one outgoing choice per state and structural size 2q, including a valid reduced listed presentation.

[SignatureBoundary](../ATL/Encoding/SignatureBoundary.lean) needs only one source state related to the decoded point. Every target-covering alternating bisimulation suffices. For this label, every faithful binary output has length greater than f(2q), and so does the elapsed time on the one-bit-per-tick transducer. This applies at arbitrarily large sizes and to arbitrary fixed decoders, including noncomputable ones with defaults on invalid words. It permits compression and arbitrary renumbering of states. It excludes a side channel for the original valuation. The exact worst-case length on this family with p supplied is p bits. [SignatureSharp](../ATL/Encoding/SignatureSharp.lean) decodes those bits to one state with the same label. The full relation is a bisimulation.

**Players.** Independently, at every size m = d+2 take one state, one atom, f(m)+1 players and d+1 actions for the first player alone, all looping. Every valid listed target on these players has extensional size at least f(m)+2 after normalization. [SignaturePlayers](../ATL/Encoding/SignaturePlayers.lean) also attains this with singleton menus. A compressed dictionary could describe many identical menus at once. This second result concerns extensional size, with no universal bit lower bound inferred from counting repeated memberships.

Fixed signatures or a charge for the relevant information avoid the corresponding objections. The open comparison concerns matching cost conventions, including compact encodings and possible sharing. The conditional translations above stand unchanged.
