# From listed proposals to a binary CGS

[REP-004](../THEOREM_CATALOGUE.md#models-and-alternative-presentations) · [Representation comparison](model-representations.md) · [Checks](../PROGRESS.md#extensional-ats-size)

[LMO08 Definitions 2.2–2.3](https://arxiv.org/pdf/0804.2435#page=4) measure an explicit CGS by locations plus the size of the transition table and an ATS by locations plus the sum of move cardinalities. [Theorem 4.2(3–4)](https://arxiv.org/pdf/0804.2435#page=18) concerns cubic time from explicit CGS to ATS and exponential time from ATS to explicit CGS. The following results address the latter direction. The former has a separate [covering construction](model-representations.md#cgs-to-ats-with-coverage-of-every-state).

## Extensional ATS size

[LMO08 Definition 2.3, p. 4](https://arxiv.org/pdf/0804.2435#page=4) assigns each state and player a set of subsets of locations. Let q count states, k players and p atoms. Let C be the sum of move cardinalities over the distinct moves at each state and player. Write $S=q+C$. The same subset offered to two players contributes separately for each player. As elsewhere here the indexed input requires a nonempty menu at every state and player.

[Sets.support](../ATL/Encoding/ListedSetMenu.lean) lists the members of a proposal once in state order. Two supports are equal precisely when their membership predicates agree. Sets.moves drops earlier copies of the same support. Each retained proposal has distinct members and each family has distinct supports. A reduced input requires both properties, even if the original lists use different orders. In general C is at most the number M of listed memberships. On reduced inputs $C=M$.

[Normalization](../ATL/Encoding/ListedSetRows.lean) is an optional transformation of typed inputs. It keeps states, labels, player and atom signatures, start and formula. For each action in either presentation there exists an action in the other with the same membership predicate. This preserves the singleton law in both directions. For a valid source, [alternating bisimulation](../ATL/Encoding/ListedSetBisimulation.lean) matches each coalition before matching the complementary response. Every original ATL formula has the same truth value at every state. Action indices and table lengths can change.

### Which bits count

Let D count menu positions, $w=\operatorname{indexWidth}(q)$ and F count the bits of the formula tree including its atom and coalition fields. The [exact split](../ATL/Encoding/ListedSetSize.lean) is

| Component | Bits |
|---|---|
| Structure, including player and state headers | $B_s=q+k+2+qk+2D+M(1+w)$ |
| Alphabet header and labels | $p+1+qp$ |
| Start and formula | $w+F$ |

Each menu has at least one entry. On valid inputs every proposal occurs in a complete choice and contains a state, so $qk\le D\le M$. For a reduced valid source, or after normalizing a valid source, Lean proves

$$S\le B_s\le S(5+w)\le S(5+S).$$

The [normalized output](../ATL/Encoding/ListedSetOutput.lean) has at most $q2^C$ transition entries. Its encoded length is bounded by the structural upper bound $S(5+w)$, the label and query components, and $q2^Cw$ additional bits. The [endpoint](../ATL/Encoding/ListedSetEndpoint.lean) recovers the answer on the original model and separately bounds wire events, selection and state comparisons. Normalization is outside these costs. For reduced input the structural estimate applies directly. Reading arbitrary redundant words requires a bound in their actual length.

### Why both restrictions matter

[Repetition.exampleGame](../ATL/Encoding/ListedSetRepetition.lean) has one player, one state, m extra copies of its only move and n extra copies of the state per move. Every instance is valid and has $S=2$. Its structural length is $5+2(m+1)+2(m+1)(n+1)$. With m fixed at zero, increasing n leaves one transition. With n fixed at zero, the profile-preserving compiler emits m+1 transitions. Thus no function of S alone bounds the structural length of unrestricted listings or the number of entries emitted from them. This says nothing against the bound on reduced presentations.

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

## Binary source

[Wire.encode](../ATL/Encoding/ListedWire.lean) writes positive unary counts k, p, q and the start index. Each row has p label bits and k menus in player order. A menu starts with its positive proposal count. A proposal starts with its length, possibly zero, followed by that many state indices of width $w=\operatorname{indexWidth}(q)$. A unary count n uses n ones and a terminating zero. The query follows the last row in the existing prefix syntax.

The reader recovers the source with any supplied suffix. Whole-word decoding requires exact consumption, so every strict truncation and every nonempty extension of a code fails. [Wire.run](../ATL/Encoding/ListedBinary.lean) validates the formula with a flat syntax pass and keeps its bits. It distinguishes malformed syntax, an invalid intersection and an emitted word. [Wire.decideWord](../ATL/Encoding/ListedEndpoint.lean) returns no Boolean on either failure. Both true and false answers have semantic specifications.

Let H include the three signature headers, start index and query. The [input length](../ATL/Encoding/ListedLength.lean) and [output length](../ATL/Encoding/ListedEndpoint.lean) for T explicit transitions are

$$B=H+q(p+k)+2D+M(1+w),\qquad L=H+q(p+k)+D+Tw.$$

Each extra membership costs $1+w$ bits. Structural decoding gives $2D\le B$. Validity forces every proposal to contain a member, so $4D\le B$. The [transition bound](../ATL/Encoding/ListedExponential.lean) is $T\le B2^{\lfloor B/4\rfloor}$. This yields $L\le B+B2^{\lfloor B/4\rfloor}\operatorname{indexWidth}(B)$.

## Measured execution

[Wire.execute](../ATL/Encoding/ListedMeter.lean) agrees with Wire.run on every word. It counts field attempts, formula suffix traversal, directory entries on successful validation, menu visits, profile cells, inspections, partial row bits and emitted bits. [Cached lengths](../ATL/Encoding/ListedPrepare.lean) serve both profile generation and menu serialization. Preparation visits $D+qk$ menu cells including list ends. Partial rows and final output are separate counters, so their sum need not equal the output length.

For every B-bit word the sum is at most $2^{4B+6}$. The [malformed case](../ATL/Encoding/ListedWordBound.lean) has at most $2(B+1)$ counted events. A well-formed word with a bad intersection can still force profile enumeration.

## Growth with redundant choices

In the [two-state family](../ATL/Encoding/ListedGrowth.lean), player zero offers only {0}. Each of n further players offers {0} and {0, 1}. Every profile leads to state zero. Both states agree on the sole atom. The compiler preserves the profiles, so its output has $2^{n+1}$ destinations.

| Word | Bits | n = 10 |
|---|---:|---:|
| Listed input | $23n+24$ | 254 |
| Explicit output | $7n+18+2^{n+1}$ | 2,136 |
| One-state alternative | $3n+15$ | 45 |

The last game has one move per player. The full relation is an alternating bisimulation, and `same_truth` covers every original ATL formula over the signature. The sizes use the fixed atomic query. This example establishes exponential growth for this compiler while admitting a linear-size equivalent game.

## Source traversal

[Pull.compile](../ATL/Encoding/ListedPullCompiler.lean) is a second executable entry point. It returns the same result and the same original meter as Wire.execute on every word. It also reports source bits extracted by the field and token readers and entries of completed row and menu directories. These counters survive rejection. The fuel calculation traverses the formula suffix separately and remains in the original suffix-cell counter.

[Pull.cut](../ATL/Encoding/ListedTrace.lean) takes at most the requested prefix. Index decoding runs on this local copy. The unary reader stops at the terminator or end of input. [The directory reader](../ATL/Encoding/ListedDirectories.lean) charges each packed directory only after all its elements have been read. If a later row fails, the previously packed menu directories still count. A partially collected list that never reaches packing contributes no packed slots.

For B input bits, let R be the number of bits pulled and S the number of packed slots. [The proofs](../ATL/Encoding/ListedSlotCount.lean) exploit the positive number of labels per row. Each menu pays for its own slot and one label bit per completed row covers the outer directory. Thus $S \le R \le B$ even on failure. After a complete frame the slot count is exactly $q(k+1)$ for every query suffix.

The [refined total](../ATL/Encoding/ListedPullBudget.lean) replaces the old directory term with S and adds R. On every decodable input it is exactly the original total plus B, including rejected intersections. On malformed input it is at most $4B+2$. On arbitrary words it is at most $2^{4B+6}+B$. The sharper malformed bound requires structural failure. An empty intersection alone does not qualify.

### Why change the mask reader

The length guard in RowScan.mask traverses the entire remaining list before dropping the mask. [Pull.skipMask](../ATL/Encoding/ListedTokenPull.lean) stops after the mask or at end of input. The new syntax pass preserves the answer, remainder and token attempt count for all fuel and pending counts.

[Pull.separation](../ATL/Encoding/ListedMaskWork.lean) compares both passes on n nested strategic G operators with a one-bit coalition mask and a single atom. The formula occupies $4n+4$ bits. The successive old length guards traverse 5, 9, …, $4n+1$ list cells in reverse order. Their sum is $2n^2+3n$. The new syntax pass extracts exactly $4n+4$ source bits across all fields. Both accept. This comparison concerns list traversal in the source definitions. It does not measure compiled wall time or establish a lower bound for ATL model checking.

## Local reader work

[Local.executeJ](../ATL/Encoding/ListedLocalCompiler.lean) returns the entire Pull.compile report together with six additional counters. The erasure theorem applies to every binary word. The source reader and the formula reader share the same index primitive.

| Counter | Unit |
|---|---|
| copies | One cell constructed in a complete fixed-width prefix |
| indexCells | One cell of a copied state or atom index inspected locally |
| lengths | One cell in an explicit label, menu or directory length check |
| staged | One successful element retained while the remainder of a list is read |
| conses | One output list cell constructed after the recursive tail succeeds |
| labelSlots | One label entry in a completed label vector |

[Prefix accounting](../ATL/Encoding/ListedLocalWork.lean) follows the return path of Pull.cut. Truncation still consumes source bits. A short cut returns no list and therefore builds no prefix cells. A complete index whose value is out of range incurs both the copy and the local scan. Directory slots already belong to the previous report. The new length counter covers the explicit check before packing them.

[Collection](../ATL/Encoding/ListedStaging.lean) separates retaining a head from constructing the final list. Each element consumes at least one source bit on success. A collection adds at most two events per such element, or three if the completed list undergoes a length check. The [frame](../ATL/Encoding/ListedLocalFrame.lean) bound follows by nesting these estimates. At most two events per bit cover a copied index. Membership collection adds two, proposal collection adds three, and packing player and row directories adds three each. The alternative label path fits the same budget.

Let R count extracted source bits and B count input bits. The extra counters sum to at most $13R$. Adding them to the earlier total gives at most $17B+2$ on structurally malformed words and $2^{4B+6}+14B$ on all words. The first estimate does not cover failed intersections in a decodable structure.

[Balance](../ATL/Encoding/ListedStagingBalance.lean) holds on arbitrary words. Copies equal index cells plus label slots. Constructed cells never exceed retained heads. A strict deficit implies frame failure. Once the frame is complete the two counts agree for every query suffix, even a malformed one. Equality alone does not establish a successful frame.

[The late failure theorem](../ATL/Encoding/ListedIndexStaging.lean) takes an arbitrary list of n valid state indices followed by an unreadable index of width w. Exactly n heads are retained and zero list cells are constructed for that collection. Each of the copy and index counters equals nw for a truncated last index and (n+1)w for a complete invalid code. Successful collection of n indices constructs all n cells and leaves the suffix untouched.

## Index arithmetic

[Local.idx](../ATL/Encoding/ListedLocalWork.lean) handles start states, proposal destinations and formula atoms. It cuts the requested prefix once. [Arithmetic.read_eq](../ATL/Encoding/ListedArithmeticIndex.lean) proves equality with readIndex on arbitrary input, including the typed index and the exact remaining suffix. The reference decoder stays available as a specification.

For domain size q let $w=\operatorname{indexWidth}(q)$. The minimum width is one. The [accumulator](../ATL/Encoding/ListedAccumulator.lean) starts at zero and takes digits from most to least significant. Each digit b changes a to $2a+b$. The intermediate double and the sum fit the prefix length after this step. Adding b changes only the low bit. The stored digit list places the least significant digit first.

The [comparator](../ATL/Encoding/ListedRangeCheck.lean) prepares the inclusive bound q−1 by parity and halving. It compares all w digit pairs, letting the more significant unequal pair decide. Using q−1 handles powers of two without truncating q. An explicit nonzero check rejects the empty domain. For q = 1 the zero bit denotes the sole state and the one bit is invalid.

### Counts and register operations

[Arithmetic.field_eq](../ATL/Encoding/ListedArithmeticPass.lean) relates the instrumented arithmetic to the original result and the index-cell counter. Each complete field incurs w doublings, w low-bit additions, w halvings, w parity operations and w digit comparisons. Unused codes pay the same counts as successful fields. A truncated prefix pays for extracting the available bits in the earlier report and performs none of these five operations.

[Arithmetic.cells_input](../ATL/Encoding/ListedIndexCells.lean) bounds the sum of complete field widths by the input length B on every execution path. A positive unary header read at any offset gives $q\le B$. Put $W=\operatorname{indexWidth}(B)+1$. The extra position accommodates the domain itself, including a power of two. The [reservation](../ATL/Encoding/ListedArithmeticBudget.lean) assigns $6W+3$ positions per index digit. Four sweeps cover the arithmetic above, two allow for decrement and zero testing, and three units cover the comparison and two digit-list cells. Reserving the latter two sweeps for every digit overestimates the work done once per field.

| Word class | Upper bound including the previous event total |
|---|---|
| Structurally malformed | $(6\operatorname{indexWidth}(B)+26)B+2$ |
| Arbitrary | $2^{4B+6}+(6\operatorname{indexWidth}(B)+23)B$ |

A separate [digit implementation](../ATL/Encoding/ListedDigitRegister.lean) shifts the contents of a fixed-width register and inserts a bit in one sweep. It propagates a borrow to decrement the binary domain and signals underflow for zero. [Arithmetic.register_eq](../ATL/Encoding/ListedRegisterReader.lean) proves the final register equals the reversed prefix and accounts for exactly $w^2$ digit visits during accumulation. The acceptance test agrees with readIndex on each complete field. With the domain supplied in binary, initialization, shifts, borrow propagation, copying the low part of the bound and comparison together use at most $w^2+4w+1$ positions. Arithmetic.covered proves that this fits the field reservation. The digit implementation checks acceptance. The compiler also returns a natural value wrapped in Fin.

## Unary header preparation

[Header.execute](../ATL/Encoding/ListedCachedCompiler.lean) reads the three unary signature fields and returns the previous Local.executeJ receipt plus a separate preparation count. Equality holds for every word. The [scanner](../ATL/Encoding/ListedHeaderScan.lean) accounts for each leading one, the terminator if present and every binary increment. The original receipt already counts the source bits and field attempts. Zero is rejected as a signature value. A missing terminator still incurs all increments on the return path.

The [binary counter](../ATL/Encoding/ListedCarry.lean) keeps its low digit first and extends on overflow. Let V(n) count visited positions, including a new high digit when needed. A carry through t ones clears those t positions and sets one more. Consequently

$$V(n)+\operatorname{popcount}(n)=2n.$$

Each increment can touch several digits. Their sum is bounded by twice the unary value. The [width proof](../ATL/Encoding/ListedHeaderWidth.lean) shows that the counter has minimal length. The reader retains the previous digits, representing n−1 for a positive header n. Padding the empty list to a single zero supplies both the minimum width and the inclusive limit for the one-state case. Neither a logarithm nor repeated division is needed to construct the cache.

For a positive terminated header, the [extra count](../ATL/Encoding/ListedHeaderExact.lean) is $F(n)=n+V(n)+\operatorname{indexWidth}(n)$. The terms count natural successors, digit visits and the traversal that measures the padded limit. A complete signature costs $F(k)+F(p)+F(q)$ for every suffix. If the third header ends after n ones without a terminator, its extra count is $n+V(n)$. A zero third header adds no extra events. The original meter records its terminating zero and failed field attempt.

### Reuse and scope

[Header.stage](../ATL/Encoding/ListedHeaderBind.lean) keeps preparation work on failure. The [cached frame](../ATL/Encoding/ListedCachedFrame.lean) shares the state reader between the start index and all proposal destinations. The atom reader is retained for every atom in the query. The same preparation procedure measures the player header. Coalition masks use the player count directly.

Write $B$ for the input length and $W=\operatorname{indexWidth}(B)+1$. The [revised reservation](../ATL/Encoding/ListedCachedBudget.lean) allows $3W+2$ positions per complete index digit for the shift, addition, nonzero guard, comparison and digit construction. This removes $3W+1$ positions per digit from the previous arithmetic reservation. The preparation count adds at most $4B$ events. An additional $WB$ positions cover the separate natural counter maintained for typed sizes. The balance theorem relates both budgets exactly, so the new budget need not be smaller for a short or malformed input.

| Word class | Combined upper bound |
|---|---|
| Structurally malformed | $(4\operatorname{indexWidth}(B)+27)B+2$ |
| Arbitrary | $2^{4B+6}+(4\operatorname{indexWidth}(B)+24)B$ |

## Directory access

The [array writer](../ATL/Encoding/ListedArrayWriter.lean) appends into an array with a requested capacity. Each append records one logical write and one advance. A block preserves every earlier cell. At offset i from the previous end the new array returns exactly element i of the input list, including failure beyond its end. Local.packJ now uses this writer in both directory layers. The resulting accessor equals Field.pack.

[Directory.executeFlat](../ATL/Encoding/ListedDirectoryFrame.lean) is a second entry point. It first reads the nested directories. After successful syntax validation it creates a [flat image](../ATL/Encoding/ListedDirectoryImage.lean) for the row compiler. It returns the same receipt and header count as Header.execute on every word. Account for the extra construction separately via Directory.constructionReserve.

For q states and k players the image contains $S=q(k+1)$ cells.

| Region | Address | Content |
|---|---|---|
| Menus | $ik+j$ | Listed proposals of player j at state i |
| States | $qk+i$ | Label vector of state i and pointer $ik$ |

The [layout proof](../ATL/Encoding/ListedDirectoryLayout.lean) establishes distinct menu addresses for distinct pairs. The state entries store successive bases starting at zero and advancing by k. Lookup uses the stored base, so it avoids multiplying the state number by k at each query. Checking the player number prevents reading a different state's menu. The raw lookup rejects exactly when the state or player index is out of range, including either empty dimension.

### Address arithmetic

Let $D(N)=\operatorname{indexWidth}(N+1)$. The extra representable address is the cursor just beyond the last write. For example, an eight-cell array has a last index of seven and a final cursor of eight. The [binary adder](../ATL/Encoding/ListedAddressAdder.lean) propagates the carry across D positions and returns an overflow flag. Both additions for a valid lookup fit. [Directory.access](../ATL/Encoding/ListedDirectoryAccess.lean) returns the same answer as the natural-index implementation. It charges two array probes and $2D(S)$ adder columns on success. A rejected coordinate incurs neither of those charges. The dimension checks still perform work.

The [construction schedule](../ATL/Encoding/ListedDirectoryBudget.lean) charges $(S+q)D(S)$ adder columns for advancing through S cells and forming q successive bases. The nested writes already belong to the previous report. On malformed syntax the additional reservation covers only advances for completed nested directories. With n complete rows followed by a failed final row, [Directory.broken_compiler](../ATL/Encoding/ListedDirectoryFailure.lean) proves rejection with exactly nk packed slots. No partial outer array is charged. A failed intersection after successful syntax still pays for the second image.

For B input bits, [the construction subtotal](../ATL/Encoding/ListedDirectoryEndpoint.lean) includes the earlier cached reservation and the new write and advance budget.

| Case | Upper bound |
|---|---|
| Malformed syntax | $(5D(B)+27)B+2$ |
| Arbitrary input | $2^{4B+6}+(7D(B)+25)B$ |
| Additional charge for r supplied requests on an encoded frame | $r(2D(B)+2)$ |

Directory.with_requests takes an explicit request list. The instrumented compilers below supply this list directly. The construction subtotal excludes those reads.

## Compiler lookup schedules

[Schedule.execute](../ATL/Encoding/ListedRequestCompiler.lean) offers two executable schedules. Both return the exact Directory.executeFlat receipt and header count on every word. The additional record contains the ordered flat requests, the ordered local menu reads, the flat charge and the number of state-player pairs. These are source-level traces of the instrumented schedules. Equality of receipts does not determine the memory accesses of optimized native code.

[Selection](../ATL/Encoding/ListedRequestTrace.lean) logs one coordinate for each player, in order, even when the profile has no unique destination. [Row preparation](../ATL/Encoding/ListedRequestRow.lean) fetches the label using player zero, then measures each menu once. In the reference implementation `viaVector`, the size vector supplies one [radix read](../ATL/Encoding/ListedRequestWidths.lean) per player for generation and one for the unary output headers. It also supplies the visit and log projections. The generator constructs the tail once. It does not reread all menu lengths for each profile.

Let T be the sum of profile counts over all q states with k players. This definition also applies to failed intersections. Write $H=qk$ and $L=q(k+1)+kT$.

| Schedule | Flat requests | Local menu reads | Reserved vector operations |
|---|---:|---:|---:|
| Direct | L | 0 | 5H |
| Buffered | H | L | 7H + L |

In [direct mode](../ATL/Encoding/ListedRequestModes.lean), each state contributes one label request, k size requests and one sweep of k players per profile. Player zero is deliberately read twice before the profiles. Buffered mode materializes the k label/menu pairs of each row in a vector. It reads the same coordinates from the vector in exactly the original order. [The count proof](../ATL/Encoding/ListedRequestCount.lean) shows that the reduction in flat requests is $q+kT$. The transfer to local reads is explicit. The common five vector operations per pair cover size storage, two size reads and two accounting projections. Buffering adds a write and a log projection per pair. This reservation includes instrumentation work.

All flat coordinates are valid. With $C=2D(S)+2$ and $A=D(B)+1$, [the exact flat charge](../ATL/Encoding/ListedRequestBill.lean) is C per request. The [vector reservation](../ATL/Encoding/ListedRequestBudget.lean) assigns A per operation. The following terms are added to the same construction subtotal on decodable inputs.

| Schedule | Additional reservation |
|---|---:|
| Direct | $LC + 5HA$ |
| Buffered | $HC + (7H+L)A$ |

[The exact comparison](../ATL/Encoding/ListedRequestComparison.lean) favors buffering precisely when $(2H+L)A < (q+kT)C$. The flat charge always decreases, while either combined reservation can be smaller. No automatic selection is assumed. The comparison uses the known profile count and does not price a preliminary pass to obtain it.

[On arbitrary B-bit words](../ATL/Encoding/ListedRequestBound.lean), the external trace is empty exactly on syntax failure. A structurally valid encoding with a failed intersection still runs the entire schedule. Buffered flat requests are bounded by B. Direct requests and buffered local menu reads are bounded by $B+B2^{\lfloor B/2\rfloor}$, with divisor 4 in the exponent on valid inputs. Schedule.concrete applies Directory.with_requests to the generated trace. The two budget theorems include the vector term separately.

## Explicit profile traversal

[Schedule.finish](../ATL/Encoding/ListedRequestRow.lean) uses the action cursor in the vector reference. The current row writer retains this action traversal and changes how it obtains sizes. Each joint profile is a [list of local action indices](../ATL/Encoding/ListedProfileSpine.lean) in player order. The specification remains a dependent function with a separate legal range at each player. Every generated list is the encoding of such a function. The proofs of membership, injectivity and order exclude missing, duplicated or reordered profiles. Two equal proposals at distinct menu positions still give distinct action indices.

[Path.build](../ATL/Encoding/ListedProfileBuild.lean) generates each suffix list once. Extending an alternative prepends its index to each existing suffix and constructs one outer enumeration cell. The builder passes the rest of the output as an accumulator instead of copying a completed block. The empty signature has one empty profile and no action nodes. For a source with q states the number of action nodes N plus q is exactly the previous profileCells count. The latter already includes the outer enumeration cells.

### Retrieving actions

The [two traversals](../ATL/Encoding/ListedProfileWalk.lean) differ only in how they obtain each player's action. Seeking from the start to zero-based position i visits i+1 cells. An out-of-range seek returns no value after visiting all cells. For generated profiles, every selection succeeds at the requested position. The cursor consumes the first remaining action and forwards the tail. Player order and the menu request sequence are unchanged.

| Action reads | Per profile | Across T profiles |
|---|---:|---:|
| Restart at the head | $k(k+1)/2$ | $Tk(k+1)/2$ |
| Advance the cursor | k | Tk |

[Path.emit_eq](../ATL/Encoding/ListedProfileEmit.lean) checks the selected proposal lists, emitted results, inspection counts and ordered log through the recursive evaluation. Failure to resolve a profile does not skip later profiles. [Path.restart_formula](../ATL/Encoding/ListedProfileAccounting.lean) proves the aggregate identity. One player gives equal costs. At least two players give a strict saving on a decoded source. These counts compare two explicit list algorithms. They make no assumption about the runtime complexity of the original compiled Fin.cases functions.

### Reading the receipt

[Path.meter](../ATL/Encoding/ListedProfileReceipt.lean) reconstructs the counts from a single instrumented execution. On a decodable source the new action count is profileCells minus q. The number of menu alternatives D is menuVisits minus qk. The cursor reads equal the length of the direct trace, or the buffered internal trace, minus the q(k+1) label and measurement requests. On syntax failure all three new counts vanish. This statement concerns profile work only. Earlier input costs still apply.

For the vector reference, [Path.total](../ATL/Encoding/ListedProfileBudget.lean) adds $2N+2D+Tk$ to the schedule reservation. Each new action costs one suffix visit and one action write. The option list costs one entry and one iteration per alternative. The two directory modes pay the same addition, so their comparison remains unchanged. For B-bit input this addition is bounded by $3B2^{\lfloor B/2\rfloor}+B$, with divisor 4 in the exponent for a valid source. These are counts of logical list operations. Representation of action integers, physical sharing and traversal of nested radix functions still need independent costs.

### A single-profile witness

[Path.single](../ATL/Encoding/ListedProfileWitness.lean) gives each of k positive players one proposal containing the sole state. The atomic query and the game together occupy $6k+11$ bits. There is exactly one profile. Its action list has k nodes. The cursor takes k reads and the full additional reservation is 5k. Restarting takes $k(k+1)/2$ reads. Path.no_linear_restart constructs a valid source for every natural coefficient C on which restarting exceeds C times the input length. The lower bound concerns this retrieval algorithm only.

## Shared menu cursor

[Schedule.runRow](../ATL/Encoding/ListedRequestRow.lean) fetches the label separately, then [walks the player indices](../ATL/Encoding/ListedRadixCursor.lean) in order. Each frame measures one menu and keeps its size while the remaining players are processed. On return it uses the same size twice. The [first countdown](../ATL/Encoding/ListedRadixExpand.lean) prepends action blocks from the largest action to zero, so the final order is ascending. The second writes the unary field onto the header suffix. The empty suffix contributes one empty profile and no header bits. [Agreement](../ATL/Encoding/ListedRadixFold.lean) and `runRow_eq` give the same reports and ordered requests as `viaVector` for any reader.

For a row with k players, sizes $d_i$ and $D_s=\sum_i d_i$, the [charge](../ATL/Encoding/ListedRadixCharge.lean) is

$2V(k)+3\sum_i V(d_i)+(2D_s+3k+1)+k.$

[Binary decrement](../ATL/Encoding/ListedRadixBorrow.lean) from n to zero visits $V(n)=2n-\operatorname{popcount}(n)$ digit positions, exactly as many as incrementing from zero to n. [Register replay](../ATL/Encoding/ListedRadixRegister.lean) relates the two countdowns to the generated blocks and fields. The first term covers the player counters. The second covers size measurement and both countdowns. The remaining terms count control tests, including termination, and one retained size per player. Lean uses natural numbers here. The digit model specifies the arithmetic work independently of their runtime representation.

Write $D=\sum_s D_s$ and $H=qk$ for q states. Positive sizes give $H\le D$ and the B-bit source satisfies $2D+H+q\le B$. Thus the reservation $8D+8H+q$ is at most $6B$. [Radix.total](../ATL/Encoding/ListedRadixBudget.lean) removes the old five vector operations per pair at the reserved width and two list operations per alternative before adding this reservation. Menu scans, emitted bits, profile cells and directory reads retain their separate charges. Syntax failure incurs no menu allowance. A decoded input with a failed intersection still pays for preparation. The buffered and direct totals change by the same amount.

[Projection comparison](../ATL/Encoding/ListedRadixForward.lean) counts one base fetch and each forwarding layer during profile generation. Nested tails take $k(k+1)/2$ steps in that model. The cursor takes k player steps. Even with one profile the distinction persists, with a new reservation of $16k+1$ for the one-state family. This comparison concerns generation only. The reference header already accessed the vector directly.

## State identifier comparisons

[Path.evaluate](../ATL/Encoding/ListedProfileEmit.lean) uses [intersection](../ATL/Encoding/ListedStateScan.lean) for each profile. Its first projection returns exactly the previous destination and inspection count, including rejection. The second projection measures work on identifier fields. [The comparator](../ATL/Encoding/ListedStateDigits.lean) uses the same fixed-width encoding as the wire reader. For q states let $w=1+\lfloor\log_2(\max(1,q-1))\rfloor$. Even a one-state game has one digit per identifier. Each comparison reserves $2w$ positions for the two fields and tests paired digits through the first mismatch. A match costs exactly $3w$ units.

[Search](../ATL/Encoding/ListedStateProbe.lean) visits the suffix before deciding whether to compare the head. For example, searching for 2 in [2,2,2] examines all three cells and the end marker but performs one equality comparison. A failed proposal does not cancel the inspection count of the others. Repeated identifiers cannot manufacture a second successor because candidates come from the distinct state list.

For selected lists of total length L, at most $qL$ comparisons occur. [Row aggregation](../ATL/Encoding/ListedStateRows.lean) works with arbitrary request tags. The comparison charge is at most $3w$ times the reported inspections. A second [bound by payload](../ATL/Encoding/ListedStateMass.lean) uses the fact that the selected length in row s is at most its total membership count $M_s$. If each row generates at most N profiles, summing over the rows gives

$3Nq\sum_s M_s w \le 3NB^2.$

Here B is the bit length of the input. All membership fields together occupy at most B bits, and $q\le B$. Decoding alone gives $N=2^{\lfloor B/2\rfloor}$. Validity improves this to $2^{\lfloor B/4\rfloor}$ because every listed proposal then contains a state. The latter bound applies to the measured work and requires the validity hypothesis.

[StateWork.total](../ATL/Encoding/ListedStateBudget.lean) adds the smaller of the inspection allowance at width indexWidth(B) and the decoded payload bound to Radix.total. It uses the decoded bound even if validation fails after the last profile. Syntax failure incurs no comparison allowance. The direct and buffered modes receive the same increment. This preserves their strict ordering. The source sum describes the intersections used by the writer. It is not a second pass required of the compiler.

## Reverse model machine

[Model.comparison](../ATL/Encoding/ListedProjectComparison.lean) starts at the ordinary input head on a pointed listed frame. Player, atom and state counts are positive. Menus are nonempty and every complete profile has exactly one common successor. There is no formula on either tape. A placeholder atom only instantiates the semantic library. The output parses as an explicit CGS with empty suffix. Equality on states witnesses alternating bisimulation, covers both carriers and matches the designated states.

The [reader](../ATL/Encoding/ListedProjectAnswer.lean) first copies N bits in 3N+2 ticks. On twenty work tapes each stack step costs two simultaneous ticks. The program measures identifier width, saves the unread suffix at each row, generates all profiles from the arities, looks up the selected proposals, reverses the stream, resolves intersections, writes target indices and resumes at the next label. No event log is produced. At first halt cell i+1 contains exactly output bit i, with blanks past the end. This is a transducer on valid models. It does not include deciding whether an arbitrary input is a model.

[Bounds](../ATL/Encoding/ListedProjectTotal.lean) include input preparation and output. Let M count every occurrence in every proposal, B = q+M+p for q states and p atoms, and R = (B+1)(B+8). Time is at most 384·2^⌊N/4⌋·N³ and also at most 384·2^M·R³, hence at most 2^(7B+18). A reduced presentation has distinct supports per menu and no repeated member within a proposal. Then q+M is the extensional ATS size of [LMO08 Definitions 2.2–2.3](https://arxiv.org/pdf/0804.2435#page=4). The explicit p term pays for the supplied alphabet. No normalization pass is assumed. Repeating an identifier preserves the intersection and can make the input arbitrarily long at unchanged extensional size.

This proves the exponential direction of [Theorem 4.2(4)](https://arxiv.org/pdf/0804.2435#page=18) for this convention by a direct enumeration. It does not require the intermediate implicit CGS of the paper. See [tests](../checks/ListedProjectModel.lean).

## Physical intersection

[Resolve.physical](../ATL/Encoding/ListedProjectPhysical.lean) assumes positive k and the selected fields in reading order. The machine tests each of the 2^d words of width d = indexWidth q exactly once per group. It reads a proposal as a disjunction over its occurrences, then takes a conjunction over players. Repeated identifiers cannot increase the success count. A successful code must occur in the first proposal. This excludes unused codes even when q is not a power of two. With no players the unused code 11 for q=3 passes vacuously.

[Resolve.singleton](../ATL/Encoding/ListedProjectSingleton.lean) identifies a singleton list of successful words with the typed resolver returning that state. The first halt reports validity for the whole row. On success the output is exactly the emitted target fields. On failure it can contain partial data and must be discarded. For E profiles and D directory bits the [budget](../ATL/Encoding/ListedProjectRow.lean) is 2(E(2^d(5D+2d+5)+1)+1) simultaneous ticks. The projected stream has to be reversed before this run. [Tests](../checks/ListedProjectResolve.lean) cover unused codes, duplicates, empty and multiple intersections and failures at a later profile.

## Generating all projections

[Pipe.physical](../ATL/Encoding/ListedProjectHalt.lean) starts at one directory, just after the labels. The unary player count and unary identifier width are supplied. All other scratch tapes are blank. Preparation copies the unary menu lengths while crossing the native fields and restores the source. [Layer](../ATL/Encoding/ArrivalLayerProduct.lean) generates unary profiles in canonical order. The [wiring proof](../ATL/Encoding/ListedProjectPipe.lean) uses three tracks that Layer cannot observe. This keeps the original directory, width and previous output in place.

[Batch](../ATL/Encoding/ListedProjectRecords.lean) counts down each length-framed record and builds the binary action register by physical increments. The [exact charge](../ATL/Encoding/ListedProjectBudget.lean) for an action is the menu length in proposals plus traverse + 2 + twice P(n) + L. Each selected proposal retains its unary length and all state bits in order. The directory is restored between profiles. The first halt leaves the concatenated proposals on the output stack in reverse order above the old output, and preserves the entire source with its following field.

For k players, D directory bits and E profiles, [the tape budget](../ATL/Encoding/ListedProjectBound.lean) is

$$2(11D+9+15(2kED+(k+1)E)+E(17D+5)).$$

It includes preparation, intermediate layers, record framing, projection and all control transfers. The product E is at most 2 to the power ⌊D/2⌋. Validity improves the exponent to ⌊D/4⌋ since every proposal must then contain a state. Both bounds concern projection. The output still has to be read as groups of k proposals and resolved. See [the regression](../checks/ListedProjectPipe.lean).

## Physical projection

[LMO08 Theorem 4.2(4)](https://arxiv.org/pdf/0804.2435#page=19) requires an explicit CGS covering the ATS up to alternating bisimulation. A full profile selects one proposal per player. Projection supplies the operands for the intersection. This implementation and its constants are repository refinements.

[Project.selector](../ATL/Encoding/ListedProjectTape.lean) runs a fixed control on ten binary tapes. The inputs are a native menu with an arbitrary suffix, a low-first binary index u, a unary identifier width and any existing output stack. The [scan](../ATL/Encoding/ListedProjectScan.lean) archives every bit. Each borrow visits the low digits and returns them in reverse traversal order. After the first borrow out, it copies the selected field and still crosses the rest of the menu. Identifier width is restored after every identifier. At the first halt the source, suffix and width are intact. Scratch and index are empty. Each parallel stack transition takes two local tape ticks, including a pending write.

[Project.output_eq and inspections](../ATL/Encoding/ListedProjectMenu.lean) connect the machine specification to pick and seek. On selection the proposal field is pushed in reverse order. An empty proposal pushes its single zero terminator and succeeds. Exhaustion leaves output alone and fails, with one more list inspection than borrow tests. Both can yield [] from pick. This distinction also applies to the zero-bit representation of index zero. For any register and menu, even an empty list outside the positive-menu contract, the first halt takes at most 14M + 6|u| ticks for M menu bits.

[Project.cursor](../ATL/Encoding/ListedProjectCursor.lean) traverses any player sequence with valid indices. Action bits arrive high first with a one before each bit and a final zero. The [exact charge](../ATL/Encoding/ListedProjectCost.lean) per player before collective restoration is the menu length in proposals plus traverse + 4 + P(n) + 4L stack transitions. Here P is the earlier counter charge below and L is the canonical digit length. The equality follows from the actual borrow visits. It does not time the functional lookup. For D directory bits the first halt costs at most 24D+4 physical ticks. The output agrees with Path.walk after dropping diagnostic tags. This run assumes a prepared action stream and width.

Run `lake env lean checks/ListedProject.lean` for direct tape checks of each earlier tick, every final stack and both adjacent blanks. The tests include padding, duplicate identifiers, empty proposals, exhaustion, the last index and powers of two through 128.

## Proposal selection

[Path.walk](../ATL/Encoding/ListedProfileWalk.lean) reads an action index n and uses a [binary countdown](../ATL/Encoding/ListedPickRegister.lean) on the proposal list. The register starts at n. At each nonempty cell, subtract one. An outgoing borrow means the old register was zero, so select that cell. Otherwise continue with the decremented register. Exhaustion returns the empty list and includes the final empty-list inspection. A selected empty proposal still has its ordinary position in the menu.

[Selection.lookup](../ATL/Encoding/ListedPickCharge.lean) preserves both projections of pick for every list and index. Its initialization charge counts n successor cases, one base case and the digit visits of incrementing from zero. The initial register has length L at most the menu index width for a legal action. Predecessor steps keep this length. Successful selection pays the same digit visits again for n decrements, L more visits for the final borrow, and n+1 flag tests. With $V(n)=2n-\operatorname{popcount}(n)$ the exact additional charge is

$$P(n)=2(n+1)+2V(n)+L\le 7n+2.$$

For an exhausted list this is an upper bound. Initialization still happens, and there is no final borrow on an empty list. The previous report already counts the list inspections. [Cursor accounting](../ATL/Encoding/ListedPickWalk.lean) sums the additional charges over the generated profiles independently of the tags attached to the reads.

For a player with d actions the indices n and d−1−n cost at most $7d-3$ together. [Reversing every local index](../ATL/Encoding/ListedPickMirror.lean) permutes all complete profiles, including those with repeated proposals. The compiler does not construct this permutation. If a row has E profiles, k players and D menu entries, its extra work W satisfies

$$2W+3Ek\le 7ED.$$

[Summing over rows](../ATL/Encoding/ListedPickSource.lean), let A count all projected actions, H count state-player pairs and T count all menu entries. For N bounding the number of profiles in any one row the extra work is at most $(7N(T-H)+4A)/2$. The [reservation](../ATL/Encoding/ListedPickBudget.lean) takes the smaller of this bound with $N=\min(A,2^{\lfloor B/2\rfloor})$ and $7\lfloor B/2\rfloor 2^{\lfloor B/2\rfloor}/2$ for B input bits. Both divisions round down. Valid sources also admit the latter bound with $\lfloor B/4\rfloor$ in both places. The reservation is zero on syntax failure and identical in both schedules.

For [one state and one action per player](../ATL/Encoding/ListedPickWitness.lean) the work and reservation both equal $2k$. Each action has index zero. Register initialization and the outgoing borrow test each cost one control event, even though no register digits are visited.

## Remaining proof obligations

The target is [LMO08 Theorem 4.2(3–4)](https://arxiv.org/pdf/0804.2435#page=18). Keep the following acceptance questions separate.

| Obligation | Evidence needed to close it |
|---|---|
| Input and model sizes | [Reduced ATS inputs](#extensional-ats-size) have structural and table bounds. Account for optional preprocessing if used. The [forward size comparison](arrival-wire.md) isolates the signature assumption and counts label bits in both layouts. |
| ATS to CGS execution | [Reverse model machine](#reverse-model-machine) proves first halt, output, coverage and an exponential bound on reduced valid presentations with the signature cost stated explicitly. |
| CGS to ATS execution | [Bare.comparison](arrival-wire.md#model-and-word-interfaces) proves cubic physical time with signature costs for a self-contained shared model on valid inputs. The optional checked word interface has a sextic bound. Keep the distinction from expanded lists in the final source comparison. |
| Final comparison | Connect both bounds and their hypotheses to the two global alternating bisimulations. Keep any unmatched source assumption visible. |

A costed implementation of one suitable algorithm per direction suffices. Alternative schedules, native benchmarks, the downstream model checker and the cost of deciding bisimulation are outside this acceptance test.

## What the counts exclude

The combined budget adds reserved digit positions to source events. The directory charge counts adder columns and array probes. Dimension checks, preparing address operands, converting a binary result to a natural index, physical pointer storage, copying payloads, array allocation and internal resizing remain separate. Further costs include building intermediate lists for the flat image, runtime stack representation, storage and concatenation of diagnostic logs, physical storage for retained sizes, arithmetic inside putBits, serialization and the downstream model checker. REP-004 remains partial.

## Regression

Run `lake build` and `lake env lean checks/ListedATS.lean`. The [two-player grid](../checks/ListedATS.lean) has four states, two actions per player and a single atom marking the even column. Its four rows list 32 memberships. The compiler accounts for 28 generated profile cells and 752 inspections and writes 81 bits. The checker accepts the column player's next guarantee and rejects the row player's. One repeated membership preserves the bits but increases the scan count. Empty or ambiguous intersections reject, including failure only at the final profile of the last row.

The binary input has 161 bits. Repeating one index per row increases this to 173 and raises inspections to 784 without changing the emitted word. The last-row failure records 58 partial row bits and zero output bits. Field tests cover an out-of-range destination and an empty menu. Whole-word tests also exercise empty input, a zero header, truncation and an extra bit.

The following values come from the same grid. The old directory column is retained for comparison and removed before adding the two new counters.

| Input | Source bits pulled | Packed slots | Old directory count | Refined total |
|---|---:|---:|---:|---:|
| Missing final row bit | 151 | 6 | 0 | 221 |
| Entire query missing | 152 | 12 | 0 | 229 |
| Extra bit after query | 161 | 12 | 0 | 250 |
| Column or row query | 161 | 12 | 12 | 1,194 |
| Bad intersection in final row | 164 | 12 | 12 | 1,123 |

A trailing bit can trigger rejection by a nonempty-list test without extracting its value. Separate tests check an unterminated unary header and an unused binary index pattern with a trailing bit. The depth-100 mask example returns 20,300 guard cells and 404 source bits.

The final-index regression uses three states and two-bit indices. After two successful indices the truncated case copies four bits, the complete invalid case copies six, and both retain two heads without building the index list. A valid third index completes three cells.

| Grid case | Copies | Index cells | Length cells | Staged | Conses | Label slots | Total including earlier report |
|---|---:|---:|---:|---:|---:|---:|---:|
| Missing final row bit | 68 | 64 | 24 | 56 | 50 | 4 | 487 |
| Empty final menu | 62 | 58 | 24 | 52 | 48 | 4 | 448 |
| Missing query | 70 | 66 | 32 | 60 | 60 | 4 | 521 |
| Column query | 71 | 67 | 32 | 60 | 60 | 4 | 1,488 |
| Bad intersection in final row | 73 | 69 | 32 | 61 | 61 | 4 | 1,423 |

### Exhaustive short inputs

Run `lake env lean checks/ListedShort.lean` after building the library. The [executable sweep](../checks/ListedShort.lean) visits the empty word and both one-bit extensions at every level through depth 19. It compares both traced schedules with the flat, cached and original receipts, checks the preparation bound, verifies the copy identity and staging inequality, and tests the local work and malformed bounds. Among 1,048,575 inputs, 1,048,525 are malformed, 38 fail the intersection test and 12 produce a game. There are zero discrepancies. This finite check complements the general proofs above. The kernel checks the definitions, while the message assertion tests the evaluated counts.

### Index boundaries

Run `lake env lean checks/ListedArithmetic.lean`. The [index sweep](../checks/ListedArithmetic.lean) tests every domain from 0 through 257 and every prefix up to the field width. It finds 43,948 truncated prefixes, 33,153 accepted codes and 11,053 complete rejected codes, with zero mismatches. For complete inputs it also compares a read with the suffix [true, false], checks the register result against reference acceptance, and tests sweep counts and reservations. The finite sweep supplements the general theorems.

### Header checks

Run `lake env lean checks/ListedHeaders.lean`. The [header check](../checks/ListedHeaders.lean) covers counts 0 through 1,025 with a suffix after a terminator and with no terminator. Separate kernel examples cover the third header failing after two successful reads.

| Header | Digit visits | Padded width | Extra events |
|---|---:|---:|---:|
| 1 | 1 | 1 | 3 |
| 7 | 11 | 3 | 21 |
| 8 | 15 | 3 | 26 |
| 9 | 16 | 4 | 29 |

For the two-player grid, preparation contributes 22 events. The revised combined reservation is 4,902 for either query and 4,922 for the final-row failure. The earlier totals in the grid tables record narrower sets of events.

### Directory checks

Run `lake env lean checks/ListedDirectory.lean`. The [directory regression](../checks/ListedDirectory.lean) checks all 289 shapes with q and k from 0 to 16. For each shape it tests both implementations at every valid coordinate and two additional indices on each axis, covering 28,900 coordinate pairs in total. The adder sweep covers all 87,381 pairs of operands at widths 0 through 8. Separate kernel examples cover the first and last cells, crossing a row boundary, empty dimensions, a large invalid index and overflow.

The [grid](../checks/ListedATS.lean) has four states and two players. The extra construction reservation is 300 for either query and for the invalid final intersection. Truncating the last row leaves six packed slots and a reservation of 48. Omitting the query leaves twelve packed slots and a reservation of 96. These figures exclude lookup requests.

### Schedule regressions

Run `lake env lean checks/ListedATS.lean`, `lake env lean checks/ListedRequests.lean` and `lake env lean checks/ListedShort.lean`. The [grid](../checks/ListedATS.lean) has 16 profiles across its four rows. The direct and buffered traces have 44 and 8 flat requests respectively. A repeated membership preserves both counts. Adding one duplicate proposal to the second player's menu in every row raises the direct count to 60 while the buffered count remains 8. The late failed intersection produces the same trace lengths as the original grid. Truncation, a missing query and a trailing bit produce empty traces.

The [family regression](../checks/ListedRequests.lean) constructs the expected ordered requests independently for n from 0 through 10. For these games $q=2$, $k=n+1$ and $T=2^{n+1}$. The following figures exclude the common subtotal.

| Case | Direct flat reads | Buffered flat reads | Direct reservation | Buffered reservation |
|---|---:|---:|---:|---:|
| Grid | 44 | 8 | 800 | 980 |
| Family, n = 0 | 6 | 2 | 108 | 136 |
| Family, n = 10 | 22,552 | 22 | 271,614 | 204,618 |

These are event and digit reservations. They do not predict elapsed time.

### Profile checks

Run `lake env lean checks/ListedProfiles.lean` and `lake env lean checks/ListedATS.lean`. The [profile regression](../checks/ListedProfiles.lean) checks a three-player game with menu sizes 2, 1 and 3, first and last actions, one-past rejection and the empty product. The executable tests compare the product with independent nested loops for all 216 triples of menu sizes from 1 through 6 and test the single-profile family from 1 through 128 players.

| Grid case | Action nodes | Menu alternatives | Cursor reads | Added events |
|---|---:|---:|---:|---:|
| Column query | 24 | 16 | 32 | 112 |
| Additional duplicate proposal per row | 36 | 20 | 48 | 160 |
| Last intersection fails | 24 | 16 | 32 | 112 |
| Truncated or surplus input | 0 | 0 | 0 | 0 |

### Radix checks

Run `lake env lean checks/ListedRadix.lean`. The [regression](../checks/ListedRadix.lean) compares generation against the vector reference and exercises the empty suffix, asymmetric sizes, 216 positive size triples and countdowns from 0 through 257. On the [grid](../checks/ListedATS.lean), menu operations cost 164 against a reservation of 196, including the late failure case. Duplicating a proposal raises the charge to 184 against 228. The grid totals change from 6,114 to 5,918 in direct mode and from 6,294 to 6,098 in buffered mode. These numbers compare accounting rules, not elapsed times.

### State comparison checks

Run `lake env lean checks/ListedStateDigits.lean` and `lake env lean checks/ListedATS.lean`. The [digit tests](../checks/ListedStateDigits.lean) cover each ordered pair of identifiers for bounds 0 through 65 and all 14,641 pairs of lists of length at most four over three states. They also check early and late mismatches, singleton domains, duplicates and empty proposals. The [grid](../checks/ListedATS.lean) uses 1,232 comparison units against a reservation of 18,048. Repeating a menu entry increases these to 1,848 and 27,360. A late failure still consumes 1,254 units against 18,240. The reservations agree across schedules.

### Selection checks

Run `lake env lean checks/ListedPick.lean` and `lake env lean checks/ListedATS.lean`. The [selection tests](../checks/ListedPick.lean) compare the result with list indexing and the previous scanner on menu lengths 0 through 65 and indices 0 through 129. They include 24 further trials near powers of two up to 1,024. The [grid](../checks/ListedATS.lean) uses 144 units against 960 reserved, including the late failure case. The repeated-menu variant uses 292 against 2,112 in both modes.

### Extensional size checks

Run `lake env lean checks/ListedSets.lean`. The [regression](../checks/ListedSets.lean) uses an independent two-state cardinality calculation on all 2,401 ordered quadruples of proposals drawn from the seven lists of length at most two. It checks size, normalized memberships, a second normalization, the length split and agreement on a strategic next query including rejection. A second sweep covers 289 combinations of repeated moves and identifiers.
