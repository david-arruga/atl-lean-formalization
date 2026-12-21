# From a pointed explicit CGS to a binary ATS

[REP-004](../THEOREM_CATALOGUE.md#models-and-alternative-presentations) · [Semantic construction](model-representations.md#cgs-to-ats-with-coverage-of-every-state) · [Converse](listed-ats.md) · [Checks](../checks/ArrivalWire.lean)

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

[Numbering](../ATL/Model/ArrivalNumber.lean) lists starts first, then hits by source state and canonical profile. The two inverse laws and absence of duplicate profiles justify using list positions as state identifiers. [Rows](../ATL/Encoding/ArrivalRows.lean) filter by a player's action and contain exactly the corresponding hit identifiers. Their intersections are singletons. Distinct actions yield disjoint nonempty sets. [Correctness](../ATL/Encoding/ArrivalCorrect.lean) matches each coalition before the opposing choices in both directions. The projection covers both carriers, preserves every original ATL formula and matches the designated start. The formula is copied unchanged.

- [Expanded](../ATL/Encoding/ArrivalWire.lean) emits the existing listed format. The reverse compiler and query checker recover the original Boolean answer.
- [Shared](../ATL/Encoding/ArrivalShared.lean) emits four positive headers for players, atoms, states and dictionary keys, the initial index, one key per state, the dictionary and the query. A row contains labels and ordinary listed menus over the **full target carrier**. References address the source-sized dictionary. A successful parse consumes the entire word. Parsing a general table is structural. Validity is proved for the writer's image.
- [Direct](../ATL/Encoding/ArrivalWriter.lean) computes the same shared word without searching for each hit. [Offsets](../ATL/Encoding/ArrivalOffset.lean) place a hit at $q+\sum_{t<s}D_t+\mathrm{rank}(j)$. The [scanner](../ATL/Encoding/ArrivalScan.lean) increments that address on every profile including misses. Its out-of-range fallback is unreachable on these scans. The reference array holds projected states in copy order. On every input, decoding and expanding a successful write recovers the exact listed value. A malformed CGS produces no output.

## What the counts buy

[Shared size](../ATL/Encoding/ArrivalSharedSize.lean) bounds the full word by $3N+2N^2+N^2(3+w(q+m))$. This pays for references, headers, labels and query. [Events](../ATL/Encoding/ArrivalEvents.lean) count $T=\sum_s D_s\sum_a d_s(a)$ action comparisons. Every row's menu counts fit the input, so $T\le Nm\le N^2$. Generating all suffix profiles once for references and once per proposal reserves at most $(k+1)(m+T)\le 2N^3$ profile cells.

These are separate estimates. They do not price decoding, repeated evaluation of dependent functions, action lookup, counter arithmetic, storage access, prefix sums, output construction or any particular machine. Multiplying the cubic reservation by another unbounded factor would lose the degree. A useful next refinement is to cache profiles once per source row and use an explicit sequential projection bound. Any final comparison must say whether the target allows row references and how the input charges players. The converse still needs its own [machine proof](listed-ats.md#remaining-proof-obligations).
