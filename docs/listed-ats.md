# From listed proposals to a binary CGS

[REP-004](../THEOREM_CATALOGUE.md#models-and-alternative-presentations) · [Representation comparison](model-representations.md) · [Checks](../PROGRESS.md#listed-ats-compilation)

[LMO08 Definitions 2.2–2.3](https://arxiv.org/pdf/0804.2435#page=4) measure an explicit CGS by locations plus transition entries and an ATS by locations plus the sum of move cardinalities. [Theorem 4.2(3–4)](https://arxiv.org/pdf/0804.2435#page=18) concerns cubic time from explicit CGS to ATS and exponential time from ATS to explicit CGS. The following results address the latter direction. The former has a separate [covering construction](model-representations.md#cgs-to-ats-with-coverage-of-every-state).

## Input and validation

[Source](../ATL/Encoding/ListedCompiler.lean) contains positive player, atom and state counts, a start state, a row per state and an original ATL input formula. Each [row](../ATL/Encoding/ListedRow.lean) contains a label vector and a nonempty menu per player. Each menu entry is a list of state indices. The type guarantees field widths and bounds. It permits empty proposals, repeated indices and repeated proposals.

No successor function is required. For each profile the [scanner](../ATL/Encoding/ListedScan.lean) selects one proposal per player, tests each state for membership in all selected lists, and accepts only one matching state. The candidate list has no duplicates. For example, the proposals {0,1} and {0} produce 0. Membership of 1 in the first proposal alone cannot justify a successor.

A row is valid exactly when every profile has a singleton intersection. The compiler rejects the entire source if any row fails. The total semantic target uses a fallback to define a function even on invalid data. No invalid row can reach successful output through that fallback.

## What success guarantees

The row writer follows the existing full-profile order. The first player is the most significant digit. A successful row contains its label bits, the positive unary menu sizes and one fixed-width destination per profile. The row reader recovers the row and leaves any suffix untouched. The full compiler returns the canonical word including headers, start and formula. The existing game reader recovers the target.

The theorem `Source.faithful` accepts an arbitrary independent resolver satisfying the intersection law. Uniqueness forces its transitions to equal the computed ones. Thus every label, action set and transition agrees at the same state indices, giving identity bisimulation and preservation of original ATL formulas. For the supplied query, the binary model checker accepts exactly when the independent interpretation satisfies it at the start.

## Measured quantities

Let q count states, k players and p atoms. Let M count all proposal membership occurrences across the source and D all menu positions. For duplicate-free set presentations M agrees with the membership term in the paper. Repeated entries contribute to the cost even when they do not change the result.

The [local estimates](../ATL/Encoding/ListedCost.lean) bound the product of menu sizes by two raised to their sum. For valid inputs every proposal occurs in some complete profile and therefore contains a state. This gives D ≤ M and k ≤ M. For arbitrary typed inputs, a menu may list many empty proposals. The D-based estimate remains applicable even then.

The [aggregate bounds](../ATL/Encoding/ListedBudget.lean) separate three quantities.

| Quantity | Upper bound on valid inputs |
|---|---|
| Generated profile cells, including suffix profiles | $q(k+1)2^M$ |
| Selection and intersection inspections | $q2^M(M+k+1+q(M+2k+2)+1)$ |
| Emitted bits | $H+q(p+M+k+2^M w)$ |

Here w is the state index width with a one-bit minimum. H includes the three unary headers, start field and formula payload. The exact output length uses each row's own menu sum and product. For invalid inputs the inspection bound replaces the exponent M and the first M inside the parentheses by D. The candidate scan still uses M. Validation and destination computation share one scan.

In the paper's explicit size convention the target has at most $q+q2^M$ locations plus transition entries. This also follows directly from `Source.explicit_size`.

## What the counts exclude

The counters are defined over typed data. Source parsing, building and accessing the indexed directories, computing menu lengths, evaluating profile projections, bit-level comparison, allocation, singleton classification and the time to concatenate and serialize fields are not fully charged. In particular a profile cell is a generated entry, not a proof of constant-time access to a complete action vector. Output length measures emitted bits. The sum in `Source.events` covers the three named quantities only. A complete machine-time claim needs a refinement accounting for the remaining operations.

## Regression

Run `lake build` and `lake env lean checks/ListedATS.lean`. The [two-player grid](../checks/ListedATS.lean) has four states, two actions per player and a single atom marking the even column. Its four rows list 32 memberships. The compiler accounts for 28 generated profile cells and 752 inspections and writes 81 bits. The checker accepts the column player's next guarantee and rejects the row player's. One repeated membership preserves the bits but increases the scan count. Empty or ambiguous intersections reject, including failure only at the final profile of the last row.
