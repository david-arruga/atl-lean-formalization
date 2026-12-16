# Logarithmic work space

[Machine conventions](machine-choice.md#common-machine-interface) · [Numbered games](claim-numbering.md) · [Verification](../PROGRESS.md#transducer-checkpoint)

## Input, work and output

A [transducer](../ATL/Complexity/Transducer.lean) starts on the left endmarker of a read-only input. A word of length m has m+2 possible input positions, including two distinct markers even when m is zero. Outward moves at the markers stay there. The work tape has positions 0, 1, … and starts blank with its head at zero. A left move from zero stays there. Each tick reads the control and the two scanned symbols. The command writes a work symbol, moves each head by at most one position, selects a control and emits zero or one bit. A halted control freezes both the internal configuration and the output.

The output prefix is absent from the transition function. Its list representation records the observable stream. List append in this definition specifies emission order and carries no claim about Lean execution cost. A transducer cannot access emitted bits, stream length, the clock or its space usage.

[WorkSpace](../ATL/Complexity/WorkSpace.lean) charges the initial cell and every distinct work position visited up to and including the first halted configuration. The theorem `visited_iff` proves that the charged cells form exactly the prefix below the recorded space. Moving right onto a blank cell costs space even if no symbol is ever written there. Erasing a mark does not reduce the count.

## Why totality bounds time

Suppose a fixed machine has r controls and b work symbols, and visits at most s cells on a fixed input of length m. The head has at most s positions and all cells beyond the prefix remain blank. The [configuration count](../ATL/Complexity/ConfigurationBound.lean) therefore bounds the number of internal configurations by

$$
r(m+2)s b^s.
$$

If the first halt occurs at t then all t+1 internal configurations are distinct. Indeed, equal configurations at two different times replay the same future on this input, including the same suffix of emitted bits. Replaying the segment up to the halt from the earlier configuration would give an earlier halt. The output prefixes need not agree. An endless writer of ones in [WriterRegression](../Audit.lean) illustrates why the first-halt assumption matters.

For a log-space map, a single machine and a single natural c serve all input words. Set $s=c⌊\log_2(m+2)⌋$. Using $2^s≤(m+2)^c$ gives the verified, deliberately loose bound

$$
|f(w)|≤t<t+1≤r(m+2)s b^s≤(m+2)^{r+1+c+cb}.
$$

The alphabet has b = 3+a symbols for a extra work symbols. This counts abstract ticks on the transducer. It does not by itself simulate a transducer on the separate one-tape decision model.

## Example and application

[Copy](../ATL/Complexity/Copy.lean) reaches its first halt at m+2 ticks, emits the input in order and visits just one work cell. It witnesses reflexivity of logarithmic-space many-one reductions.

[ClaimSpace](../ATL/Complexity/ClaimSpace.lean) defines the restricted target using a positive two-player, one-atom signature and the fixed reachability formula. The theorem `hard_of_writer` is conditional. Its premise requires a logarithmic-space transducer emitting the exact words of `instanceAt` for each fixed source machine and exponent. With that premise, the existing word map proves hardness for both the restricted language and general explicit model checking. [Sequential emission](claim-numbering.md#sequential-emission) has the required output and bounded numeric counters. [The full construction](#complete-reduction) now supplies this premise.

## Binary registers

[BinaryCounter](../ATL/Complexity/BinaryCounter.lean) starts at a marker in cell p. The next w cells store bits in increasing order of significance. Cell p+w+1 is blank. The surrounding tape is arbitrary. The marker is the local origin, so the register can be placed away from cell zero.

Each operation uses six states independent of w. State 0 enters the register. State 1 scans matching bits. States 2 and 3 travel left with the result flag. States 4 and 5 halt on the marker with that flag false or true respectively.

- Increment flips the initial ones and the first zero, if present. For old value v, new value u and carry c, `increment` proves u + c·2ʷ = v + 1. The carry is set exactly when v + 1 = 2ʷ. In that case the result is zero.
- Zero test scans the initial zeros without changing any digit. It sets the flag exactly when the value is zero. At width zero both operations set their flags and preserve the empty register.

The theorem `segment` composes individual ticks. The theorem `halts` gives a finite execution with the specified final tape and input position, no output, and every visited head position in [p, p+w+1]. The bound includes both delimiters. By `width` and `frame`, every cell outside that interval retains its old contents.

This is a local bound of w+2 cells on an initialized register. A complete run starts on a blank tape at position zero and must charge every position visited during allocation, navigation and computation. See the [global bound](#complete-reduction).

## Register control

[CounterControl](../ATL/Complexity/CounterControl.lean) places four active states per operation in one transducer. States 0–3 test for zero and 4–7 increment. The surrounding program supplies n additional states and chooses a destination for each operation and flag. A destination can start another operation immediately.

The simulation preserves every live tick, including the tape update, both head movements and the optional output bit. Local halt states are mapped to continuation labels. A frozen tick after local halt cannot be replayed blindly because the destination may already be executing its next instruction. For distinct local endpoints, `Silent.transfer` removes those repetitions and transfers the remaining nonempty segment.

Suppose a run at time s reaches a width-w register at marker p in the zero-test entry state. If the test result routes to increment, `run_pair` gives a later time u at the increment result label. The tape contains the incremented digits with the same surrounding cells, the input position is unchanged and the work head is back at p. The output prefix is identical and

$$
S(u) \le \max\{S(s), p+w+2\}.
$$

Both operations use the same interval. The bound retains earlier visits even when they lie beyond that interval. The entry assumption leaves allocation and its cost to the surrounding program.

## Input length from blank tape

[LengthRegister](../ATL/Complexity/LengthRegister.lean) uses a fixed 13-state transducer. Cell zero holds the marker. The register starts with no digits, representing zero. The machine advances past the left input marker and increments once for each bit regardless of its value.

On overflow the old digits have wrapped to zero. State 10 crosses them, writes a high one in the old blank delimiter and moves left. State 11 returns to the marker. The unused suffix supplies a new blank delimiter. The proof of `extend_body` records the required blank cell explicitly. This also covers the first increment, when the old register has width zero.

After k bits, `prefix_run` reaches state 9 with the next input symbol under the input head, the work head at zero and empty output. The digits represent k by `bits_value`. Their width never decreases, so the bound for the current prefix also covers all earlier visits. The right input marker leads to the first halt in state 12.

For input length m and final width d, `result` and `length_logspace` give

$$
S \le d+2 \le \lfloor\log_2(m+2)\rfloor+3 \le 4\lfloor\log_2(m+2)\rfloor.
$$

This includes setup and the final configuration. The empty input visits only cell zero. The result is stored on the work tape. The writer continues from this configuration.

## Continuation and navigation

[LengthNavigation](../ATL/Complexity/LengthNavigation.lean) defines `Transducer.chain` for two finite controls over the same alphabet. Every local halt of the first control transfers directly to the second start state. The proof of `Simulates.prefix` preserves the internal configuration up to control labels, the output prefix and the exact space used through the first local halt. In particular, `handoff` leaves the input head on the right endmarker and the work head on the length marker.

The four-state continuation crosses d length digits and the blank delimiter, turns at cell d+2 and returns to cell zero. Both legs preserve the entire tape and the input position. The standalone traversal works even if the destination is occupied. For the actual length layout, `unused` proves that this cell is blank.

The combined machine starts with a blank tape. The visit to cell d+2 gives a matching lower bound for the upper bound on both legs. At first halt, `round_trip` and `navigation_logspace` give

$$
S = d+3 \le 5\lfloor\log_2(m+2)\rfloor.
$$

For empty input the machine visits the marker, the delimiter and the following cell. The continuation leaves that last cell available for [scratch allocation](claim-numbering.md#counter-bounds-and-proof-boundary).

## Scratch marker and padding

[ScratchBlock](../ATL/Complexity/ScratchBlock.lean) composes the length computation with marker installation. For d length digits the original delimiter is at d+1. The installer writes a second marker at d+2. The theorem `dispatch` starts any compatible continuation there with the input head on the right endmarker and the output still empty.

The block writer uses c+4 states independent of the old width k. It seeks the old delimiter, writes c zero bits, writes a new blank delimiter and rewinds to the scratch marker. For a register starting at p with a blank suffix, `append_block` bounds all visits by the inclusive interval from p through p+k+c+1. Since the new digits have higher significance than every old digit, `append_value` preserves the old value. Both k and c may be zero.

For the first block, the run from blank tape satisfies

$$
S \le d+c+4 \le (c+6)\lfloor\log_2(m+2)\rfloor.
$$

This counts both markers and both delimiters. The theorem `grow` also handles a scratch register already containing k zeros. To reach the [required capacity](claim-numbering.md#counter-bounds-and-proof-boundary) c(d+1), the loop below invokes the extension once per length digit after padding.

## Dynamic scratch allocation

[ScratchLoop](../ATL/Complexity/ScratchLoop.lean) begins on the scratch marker after padding. It rewinds to the length marker and processes the length digits from low to high. For each digit it temporarily writes a blank for zero or a work marker for one. It travels right to the scratch marker and runs the fixed block writer. On the way back it skips the length delimiter before looking for the tag. This distinction lets it restore a zero even when the digit was adjacent to the blank delimiter.

After j digits, `after_digits` gives c(j+1) zero bits with the length restored and the input head unchanged. At d digits the next symbol is the length delimiter. The machine returns to the scratch marker and halts. When d is zero, the initial padding already supplies the required width.

For a fixed source machine and exponent, `stream_register` chooses a single c before quantifying over input words. The resulting blank-tape run emits nothing and allocates enough bits to represent the [stream ceiling](claim-numbering.md#counter-bounds-and-proof-boundary). Combining the layout bound with the capacity estimate gives

$$
S \le d+c(d+1)+4 \le (3c+6)\lfloor\log_2(m+2)\rfloor.
$$

The constants reflect this register layout and the chosen work-space measure. The literature target in [AHK02, Theorem 5.2](../BIBLIOGRAPHY.md#ahk02) is the hardness of model checking even with a fixed formula on turn-based synchronous structures. This allocation lemma supports the construction. The [complete proof](#complete-reduction) combines allocation with emission.

## Adjacent registers

[Adjacent](../ATL/Complexity/Adjacent.lean) generalizes allocation to any source marker p. With w source digits and a blank suffix, the installer writes the next marker at p+w+2. The loop starts with an empty target and adds one zero per source digit. It restores the source even when the digits encode a nonzero value. The entire interval of visits lies between p and p+2w+3 inclusive, preserving the earlier prefix. At width zero the two markers remain separated by a blank delimiter.

Starting with the length register and one scratch register, each extension uses the last scratch register as its source. The theorem `ready_bank` gives the first halt on the last marker with unchanged input position relative to the end of length measurement, empty output and a tape described by `bank`. The theorem `stable` preserves earlier cells under further extensions.

Write R = r+1 for the fixed positive number of scratch registers and w = c(d+1) for their common width. The theorem `stream_bank` selects a multiplier before receiving any input word. Each register can hold the stream ceiling. The total space bound from blank tape is

$$
S \le d+2+R(w+2) \le (4+R(3c+2))\lfloor\log_2(m+2)\rfloor.
$$

The first term includes the length register. The estimate allows for every delimiter even when the last one remains unvisited. The number of extensions is built into the finite control. Allowing it to grow with the input would require a separate resource analysis. The [reduction](#complete-reduction) uses this layout for arithmetic, input scans and output.

## Two-way register navigation

[RegisterMove](../ATL/Complexity/RegisterMove.lean) defines `Stores` by requiring that rewriting the specified marker, digits and delimiter leaves the tape identical. The invariant `Valid` permits arbitrary digits at each allocated width. It holds after allocation and survives replacing a slot by digits of the same width. Disjoint slots retain their previous contents.

Each direction uses a three-state control. The first step leaves the starting marker. The scan passes both digit symbols and blanks, then stops on the first work marker. The proof of `Valid.neighbours` rules out any intervening marker, including when a blank delimiter is the only interior cell. Each leg preserves the entire tape and input position, emits nothing and stays within the closed interval between markers.

Suppose the host machine starts the visit at time s on the right marker q. It reaches the left marker p and returns to q at time u. Since q already counts towards space at s, the theorem `visit_run` gives

$$
S(u)=S(s).
$$

A rightward move can increase space if its destination lies beyond all previously visited cells. The theorem `allocated_visit` connects this particular round trip to a complete run from blank tape with at least two registers. The combined machine halts on the last marker with the original allocation guarantee.

## Fixed-distance register calls

[RegisterAccess](../ATL/Complexity/RegisterAccess.lean) starts at a marker and calls increment or zero test on the slot d places to its left. Distance zero selects the local operation. The distance is fixed when constructing the machine. Each extra level adds a three-state leftward scan and two three-state rightward scans. The inner operation selects the return scan according to its result bit. Thus the bit survives the return without an extra tape cell.

The proof of `wrap` requires neighbouring markers both before and after the inner operation. A same-width update supplies this second condition. The theorem `other_slot` preserves each other register's original digits. Increment returns the carry bit and wraps on overflow. Zero test leaves the tape intact and returns true for zero. At width zero both flags are true.

For a positive distance all visits lie between the selected marker and the starting marker. In a host simulating the call, `remote_run` gives the original input position, output prefix and accumulated space at return. A local call may need to visit cells beyond its starting marker and uses the selected register's delimiter as an upper bound instead.

The theorem `allocated_call` starts with blank tape, allocates j+d+2 registers and accesses slot j from the last marker at distance d+1. The first halt has the predicted tape and result label within the allocator's space budget. The following construction uses the result to control a second operation.

## Conditional register operations

[RegisterBranch](../ATL/Complexity/RegisterBranch.lean) routes a test result to one of two finite controls. The selected continuation receives the tape left by the test and returns its own result bit. The two continuations may have different state counts. The theorem `Exec.branching` composes their silent execution proofs inside a common interval.

The example tests slot a and increments slot j only when the test succeeds. Both slots lie strictly to the left of the home marker. For initial values x and y, target width k, final target value z and returned bit b, `result_value` and `carry_iff` give

$$
z+b\,2^k=y+\mathbf{1}_{x=0},\qquad
b=1\iff x=0\ \land\ y+1=2^k.
$$

A skipped increment leaves the tape intact and returns false. A zero-width target holds only zero, so an executed increment returns true and leaves the target at zero. The test reads the original value even if both indices coincide. All other slots retain their digits.

The call returns to the home marker without moving the input head or adding output. The marker has already been visited at entry and bounds the interval on the right. Consequently `Exec.chain_run` preserves accumulated space exactly through the combined machine's first halt. The theorem `allocated` starts with blank tape and applies this to newly initialized registers. The general theorem `conditional` covers both branches on occupied registers.

## Terminating register loops

[RegisterLoop](../ATL/Complexity/RegisterLoop.lean) reuses the body control. A transition to the false exit goes directly to the original start. A transition to the true exit halts. Each completed call must return to the same rightmost marker without output or input movement. A finite trace therefore stays in the same interval. The theorem `Trace.execution` converts that trace to an execution of the loop, and `Exec.chain_run` preserves the output prefix and accumulated space.

The rule `ranked` requires a terminating body call from every state satisfying an invariant. Each false result must reestablish the invariant at a strictly smaller natural rank. A true result must establish the postcondition. The initial rank plus one bounds the number of calls. The rank and elapsed count belong to the proof and take no tape space.

For a remote register of width k and initial value v, use the distance to overflow as the rank. After e increments without carry the current value is v+e, and the rank is

$$
2^k-(v+e).
$$

Each false result decreases the rank by one. The final increment returns true and writes zero. The trace in `reset_trace` therefore contains exactly 2^k − v body calls, including the final one. At width zero this takes one call. Starting at zero takes a full cycle, so this construction illustrates bounded-space iteration without claiming an efficient way to clear a register. The formula counts increment calls rather than transducer ticks.

The theorem `allocated_cycle` starts with blank tape and runs the full cycle on a newly allocated slot. The first halt leaves the original bank intact within the allocation bound. This is an implementation lemma for MC-007.

## Decrement with borrow

[Decrement](../ATL/Complexity/Decrement.lean) uses the identity that complementing a k-bit integer x gives 2^k − 1 − x. Complement the digits, add one at fixed width and complement the result. If y is the final value and b is the borrow bit, then

$$
y+1=x+b\,2^k,\qquad b=1\iff x=0.
$$

At zero the result is 2^k − 1. At width zero this is zero and the flag is true. Both orders of increment and decrement restore the original digit string.

The implementation changes the increment transition table. It flips a work-tape digit before interpreting a read and flips the digit written by that instruction. Markers, blanks and the read-only input are unchanged. The theorem `tick_dual` proves that one tick corresponds to one tick on the complemented tape. The complemented tape is a proof device. No extra scan or auxiliary register is allocated.

The local operation returns to its marker. For a positive distance `remote_exec` uses the interval between the target and the home marker, preserves the input position and emits nothing. The theorem `other` preserves other slots. The composed call `round_trip` increments and then decrements the same slot, restoring the tape and reporting the original carry as borrow. The blank-tape theorem `allocated` covers the underflow case after allocation.

## Counted register transfer

[Transfer](../ATL/Complexity/Transfer.lean) uses two distinct k-bit slots to the left of the home marker. The source initially holds X and the destination holds Y. A zero test ends the loop when the source is empty. Otherwise the routine decrements the source, increments the destination and repeats. Both possible increment flags lead back to the test, so overflow cannot stop the transfer early.

After e positive iterations, let x and y be the current values and b the cumulative number of destination wraps. The invariant is

$$
x+e=X,\qquad y+b\,2^k=Y+e.
$$

The rank x drops by one on every positive iteration. The trace has X+1 body calls, including the final zero test. The counter b exists only in the proof. If X+Y is below 2^k, then b remains zero and the sum is conserved at every iteration boundary. In general the final pair is

$$
\bigl(0,(X+Y)\bmod 2^k\bigr).
$$

At width zero the first test succeeds. All cells outside the two digit ranges retain their contents, including markers and delimiters. The routine returns to the home marker with the same input position. The theorem `chain_sum` preserves prior output and accumulated space exactly under the capacity assumption. The blank-tape theorem `allocated_unit` allocates three registers, sets the first to one and transfers the unit into the second.

This construction consumes the source value. The following routine uses it to restore an operand.

## Source-preserving addition and copying

[PreservingAdd](../ATL/Complexity/PreservingAdd.lean) uses three distinct k-bit slots to the left of the home marker. The source holds X, the destination holds Y and the temporary slot starts at zero. The physical order of these slots is unrestricted.

The first loop decrements the source and increments both other slots. After e positive iterations their values are

$$
(X-e,\ (Y+e)\bmod 2^k,\ e).
$$

The source is the decreasing rank. The temporary value never exceeds X, so it fits even when the destination wraps. After the final zero test, the earlier transfer moves X from the temporary slot back into the empty source. Equal-width binary strings with equal values coincide digit by digit. Hence the final state is

$$
(X,\ (X+Y)\bmod 2^k,\ 0).
$$

Only destination digits can differ from the original tape. The theorem `exact_sum` gives the ordinary sum when X+Y is below 2^k. For Y = 0 the bound follows from the source width alone. The theorem `copy` then yields the original bit string in both slots, including the empty string at width zero.

Both phases return to the same marker. The theorem `chain_sum` preserves prior output and accumulated space exactly, including on overflow. The blank-tape theorem `allocated_copy` allocates four slots, increments the first and copies it into the second while restoring the third to zero. The fourth supplies the home marker.

## Multiplication and accumulation

[Multiply](../ATL/Complexity/Multiply.lean) uses four distinct k-bit slots to the left of the home marker. The multiplier X is consumed, the multiplicand Y is preserved, the accumulator starts at Z and the temporary slot starts at zero.

Each outer call first tests the multiplier. If it is positive, decrement cannot borrow. The machine then adds Y to the accumulator using the preceding routine, which restores Y and clears the temporary slot. After e positive iterations the four values are

$$
(X-e,\ Y,\ (Z+eY)\bmod 2^k,\ 0).
$$

The rank X−e decreases independently of accumulator overflow. The theorem `counted` gives X+1 outer body calls including the final zero test. This count excludes the cost of the nested scans and addition loops. At width zero only the final test runs.

If Z+XY is below 2^k, the theorem `no_wrap` proves that every required addition fits. The theorem `exact_product` specializes to Z = 0. For arbitrary inputs `chain_accumulate` gives the modular result, preserves all cells outside the multiplier and accumulator digits and returns to the home marker without changing input position, output or accumulated space. The blank-tape theorem `allocated_unit` includes initialization of two nonzero operands and the product 1 × 1.

The [clock specification](../ATL/Complexity/ClaimCounters.lean) uses a fixed power of m+2 for input length m. The following construction prepares the base on the allocated tape.

## Polynomial clock base

[ClockBase](../ATL/Complexity/ClockBase.lean) starts after allocation with the input head at the right marker. The earlier length register holds m and has a width determined by m. A separate full-width slot is needed for subsequent arithmetic. The loader counts every marked input position in reverse order, using one remote increment per position. It checks for the left marker after incrementing, so both markers count even for the empty word.

For an input cursor at index i and initial register value v, the theorem `scan` gives v+i+1 at the left marker if this value fits. Starting with zero at index m+1 therefore yields m+2. Carry selects a failure exit. The capacity proof excludes that exit on the allocated runs covered by `stream_base`.

The work head returns to its home marker, the original length and all other slots are preserved, and no output is emitted. The theorem `CursorExec.chain_run` permits the input head to change position while preserving the previous space usage exactly.

For a fixed source machine and exponent k, the stream ceiling bounds m+2 and every power (m+2)^e for 0 ≤ e ≤ k. This follows from the [clock specification](../ATL/Complexity/Clock.lean) and the tape width term in the [stream ceiling](../ATL/Complexity/ClaimCounters.lean). One fixed multiplier therefore suffices for all inputs. The loader computes the base. Exponentiation and conversion of its result into the game deadline remain separate operations.

## Fixed power

The fixed reachability reduction needs a game large enough to check a computation of the source machine. For an input of length $m$ the source time budget is $T=(m+2)^k$. The exponent is fixed when choosing the source machine. [ClockPower](../ATL/Complexity/ClockPower.lean) builds the sequence of calls into finite control. No register stores a variable exponent.

After the scan, incrementing the zero in slot 1 gives the initial power $1$. At stage $e$ the five slots have the following roles.

| Slot | Even stage | Odd stage |
|---|---|---|
| 0 | $m+2$ | $m+2$ |
| 1 | $(m+2)^e$ | 0 |
| 2 | 0 | $(m+2)^e$ |
| 3 | 0 | 0 |
| 4 | Home marker | Home marker |

The theorem `next_power` applies `Multiply.exact_product`. Each call consumes the current power, preserves the base and deposits the product in the zero slot. The consumed slot becomes the next destination. The capacity bound applies at $e+1$, excluding modular wraparound. The original length register remains intact throughout the sequence.

For fixed stream parameters, `stream_power` chooses a width multiplier $c$ before seeing the input. Starting from blank work tape, the machine first halts with the exact budget, empty output, input cursor at the left marker and work head at home. The calls after loading the base preserve the number of visited cells. The resulting bound is

$$
(4+5(3c+2))\lfloor\log_2(m+2)\rfloor.
$$

The five slots and the constant in this bound come from this implementation. The [literature target](../THEOREM_CATALOGUE.md#model-checking) concerns the complexity of ATL model checking. The budget limits the simulated computation. It gives no running-time estimate for the multiplication routines.

The next operation produces the [game deadline](../ATL/Complexity/ClaimCounters.lean). With $D=\max(1,m,T)$ the deadline is $2^{\lfloor\log_2 D\rfloor+1}-1$. For example, $m=2$ and $k=2$ give $T=16$ and a deadline of 31. With $m=5$ and $k=0$ the budget is 1 and the deadline is 7. The following step implements this rounding.

## Game deadline

[ClockRound](../ATL/Complexity/ClockRound.lean) computes the least number of the form $2^d-1$ that covers the input length, the source time budget and 1. This is the horizon used by the existing circular simulation. Choosing the right source register matters.

| Exponent | Register replaced | Reason |
|---|---|---|
| Zero | Base in slot 0 | Subtract both markers to recover $m$. The budget is 1. |
| Positive and odd | Power in slot 2 | The power already dominates $m$. |
| Positive and even | Power in slot 1 | The same inequality holds after an even number of products. |

The machine walks right to the delimiter of a little-endian register. On the way back it remembers whether it has seen a one. Each digit from the first one onward becomes one. For example, a register holding 8 becomes 15, while 7 stays 7. A zero register remains zero during the sweep. The caller increments it once to enforce the minimum horizon of 1. This covers the empty input with exponent zero.

The theorem `stream_deadline` starts with blank tape. One width multiplier works for every input word at the fixed stream parameters. At first halt the target stores the exact deadline. All other cells agree with the power stage, including the original length. The input head returns to the left marker and the work head to home. Output is empty and the five-slot logarithmic bound above still applies.

The horizon and register layout implement this proof of [MC-007](../THEOREM_CATALOGUE.md#model-checking). The literature target is P-hardness for a fixed ATL query. The [stream writer](../ATL/Complexity/ClaimAccess.lean) requires indexed input lookup, row generation and a bound on all cells visited during output.

## Indexed input lookup

Only claims about time zero need a symbol from the original word. The [stream specification](../ATL/Complexity/ClaimAccess.lean) asks for the bit at a zero-based index. An absent bit represents a blank cell of the simulated input tape. For example, on the word 01 the answers at indices 0, 1 and 2 are respectively `some false`, `some true` and `none`.

[InputLookup](../ATL/Complexity/InputLookup.lean) starts at the left marker with the requested index in a scratch register. For each positive counter value it decrements the register and moves right. At zero it moves right once more to account for the left marker. The input head stays at the right marker if the index is too large. Completing the countdown in that case leaves the same zero register as a successful read.

The control remembers the answer while rewinding to the left marker. Local exit labels 6, 7 and 8 encode absence, false and true respectively. No symbol is emitted. The theorem `lookup` also handles an arbitrary starting input position, with that position added to the requested index. The theorem `chain_lookup` links the routine to a preceding machine and preserves its output and measured work space exactly.

The theorem `requested` specializes this result to a game node whose request matches the value already stored in slot 3. The work head returns to slot 4. Every cell outside the consumed digits agrees with the entry tape, including the deadline for every exponent. This proof assumes the writer has loaded the index. Rows without a request can use the absent result directly. The following control handles both paths.

## Probe dispatch

[ProbeDispatch](../ATL/Complexity/ProbeDispatch.lean) uses a nondestructive zero test on the time register of a claim. A time-zero claim requires a prepared address in slot 3. Other rows can skip the scan. The table describes the tape immediately before the continuation starts.

| Row | Selected continuation | Effect on slot 3 |
|---|---|---|
| No request | `none` | Unchanged, with no required initial value |
| Requested address outside the word | `none` | Cleared |
| Requested zero bit | `some false` | Cleared |
| Requested one bit | `some true` | Cleared |

The difference between the first two rows matters for reuse of scratch space. Every other cell is preserved, including the game deadline. The two heads are back at the left input marker and work home.

The theorem `Branch.handoff` identifies where each former lookup exit goes in the combined machine. The lookup control passes directly to the selected continuation. Only the continuation's Boolean result reaches the caller. The theorem `select` relates this choice to [probe](../ATL/Complexity/ClaimAccess.lean).

The theorem `chain_probe` applies to silent continuations with a verified run in the allocated interval. It carries their postcondition to the first halt of the composite machine, preserving the previous output and measured space. The caller proves that the selected continuation retains the clock. The next layer supplies the requested address.

## Claim address

[ClaimAddress](../ATL/Complexity/ClaimAddress.lean) keeps a persistent time and address for the current claim. The exponent fixes the register layout at construction time.

| Exponent | Deadline | Time | Address | Scratch | Home |
|---|---|---|---|---|---|
| Zero | 0 | 1 | 2 | 3 | 4 |
| Positive and odd | 2 | 0 | 1 | 3 | 4 |
| Positive and even | 1 | 0 | 2 | 3 | 4 |

The numbers in the table are slot indices. The theorem `capacity` shows that the existing stream width accommodates even the first values beyond the time and address ranges. The `Counters` hypothesis requires a valid bank, the two counter values and a zero scratch register.

The machine first tests time. A positive time selects the absent continuation directly. At time zero, the test establishes exactly the condition needed to borrow the time register as the temporary zero register in source-preserving addition. Copying leaves the address intact and restores time to zero. The input scan consumes the copy in slot 3, including for addresses beyond the word.

The theorem `copy_lookup` proves equality of the whole tape at the end of the scan. The two operations preserve every cell outside the scratch digits. Inside them, the initial and final zero words agree digit by digit. Thus `execute` needs the selected continuation to run only on the original tape. The deadline is preserved through entry. The continuation determines any subsequent changes.

The theorem `chain_claim` carries the continuation's final tape and flag to the first halt, preserving cursor positions, the output prefix and measured space for silent calls. The next stage establishes the initial counter values from the deadline tape.

## Initial claim counters

[ClaimInit](../ATL/Complexity/ClaimInit.lean) prepares the first time and address pair for the [claim block](claim-numbering.md#state-and-action-order). The root and sink rows precede this block in the encoded game. This initialization emits no output.

At exponent zero the deadline replaces the base, leaving the unit power in the time slot. At positive exponents the deadline replaces the power, leaving the marked length $m+2$ in the time slot. The address and scratch slots already contain zero. The proofs `inherited` and `after_deadline` establish these facts for all three layouts.

The guarded countdown leaves the input cursor fixed and stops when the time slot reads zero. From value $v$ it performs exactly $v+1$ calls to the loop body, including the last test. A call may take multiple transducer ticks. The theorem `clear` also applies at later addresses and preserves the address, length, deadline and clear scratch slot.

The theorem `first_claim` starts with blank tape and reaches the first halt with both counters zero, the input head on the left marker and the work head at home. The five-slot space bound and stream capacity still hold. The theorem `first_probe` additionally runs the claim reader with a fixed Boolean predicate on the optional symbol at index zero. It handles the empty word and returns with the same register invariant.

The following operations advance these counters in preparation for enumeration.

## Claim counter advances

For horizon $H$, write $W=4(H+1)$ for the address range and $C$ for the number of cell values. In [ClaimAdvance](../ATL/Complexity/ClaimAdvance.lean), `claim_number` unfolds the existing [numbering](claim-numbering.md#state-and-action-order). A claim at time $i$, address $j$ and cell code $x$ has state index

$$
3 + WCi + Cj + x.
$$

Root, Win and Lose account for the first three indices. All cell values at one address must be visited before advancing the address. Time advances after all addresses.

| Counter | Valid values | First excluded value |
|---|---|---|
| Address | $0$ through $W-1$ | $W$ |
| Time | $0$ through $H$ | $H+1$ |

The stream capacity covers both excluded values. Each increment from a valid value therefore returns without carry, including the last increment. The false carry flag alone cannot tell the caller whether a limit was reached. The theorem `advance` preserves every work cell outside the selected digits. The linked call also preserves the input position, work home, previously emitted bits and measured work space.

At a known final address, `end_slice` first reaches $W$, then counts the address down to zero and advances time. For $H=3$ and $W=16$ the final transition takes $(3,15)$ through $(3,16)$ to $(4,0)$. Time 4 marks the end of the claim block and has no claim row. The traversal must exclude both values before calling the row encoder.

The following comparison detects the time limit.

## Time boundary

[TimeBoundary](../ATL/Complexity/TimeBoundary.lean) tests whether the stored time $i$ equals $H+1$. The last valid time is $H$. For example, with $H=3$ the test is false at 3 and true at 4. It tests equality, so it is false again at 5.

Write $B$ for the capacity of a register, two raised to the number of digits. The routine decrements time once and moves the clock into the cleared scratch register one unit at a time. Each move decrements time again. The resulting time digits represent $(i-1-H) \bmod B$. The theorem `subtract_trace` accounts for each borrow. Since $0 \le i < B$ and $H+1 < B$, zero occurs exactly at $i=H+1$, even when the initial decrement wraps.

The zero test selects a continuation that remembers the answer in finite control. The reverse pass transfers the scratch value back to the clock while adding it to time. One final increment undoes the initial decrement. The theorem `chain_test` proves that every tape cell, both head positions, the output prefix and the space measurement agree with their values before the test.

The combined routine `finishSlice` starts with address $W$ and $i \le H$. It resets the address, advances time and tests the new time. It returns true precisely when the original time was $H$. The address test below supplies the remaining condition for one advance.

## Address boundary

[AddressBoundary](../ATL/Complexity/AddressBoundary.lean) tests equality to $W=4(H+1)$ without storing a separate copy of $W$. The factor four is fixed in finite control. Each layer decrements the address once, then subtracts the horizon while moving it to scratch. The next layer treats the scratch register as its reference and the cleared clock register as its workspace. The innermost layer tests zero. Returning through the layers undoes every subtraction and preserves the Boolean result.

The theorem `scaled_run` covers any fixed factor whose product fits the register. The stream capacity supplies that hypothesis for four. The test restores the entire work tape, including the time counter. The linked call preserves the cursor, work head, output prefix and measured space.

After all cell values at a valid pair have been processed, `nextPair` increments the address, tests the new address against $W$ and calls the time rollover only on equality.

| Starting pair | Result | End flag |
|---|---|---|
| $(i,j)$ with $j+1<W$ | $(i,j+1)$ | False |
| $(i,W-1)$ with $i<H$ | $(i+1,0)$ | False |
| $(H,W-1)$ | $(H+1,0)$ | True |

The last result is an exit state. It has no row to encode. The theorem `consecutive` proves that the linear index $Wi+j$ increases by exactly one in every case. The following loop iterates this step.

## Pair traversal

[PairTraversal](../ATL/Complexity/PairTraversal.lean) starts with blank tape, computes the horizon and initializes the counters at $(0,0)$. Write $W=4(H+1)$ and $N=(H+1)W$. At entry number $q$ with $0 \le q<N$, the two counters contain

$$
(i,j)=(\lfloor q/W\rfloor, q \bmod W).
$$

For example, at $H=1$ the first eight entries visit addresses 0 through 7 at time zero. The next eight repeat those addresses at time one. The final step reaches $(2,0)$ and exits. There is no seventeenth call.

The proof witness `Walk` records a tape at every call boundary. Its `step` field certifies the actual pair routine at each entry. The history exists only in the proof. Division and remainder describe the counter values mathematically. The transducer uses increment, boundary tests and reset.

- `Walk.trace` gives exactly $N$ body calls, including the final true exit.
- `Walk.visits` gives each valid pair a unique call index. It uses uniqueness of the stored binary words to rule out two interpretations of the same counters.
- `complete` links the loop to initialization and proves first halt at $(H+1,0)$. The clock and input length are intact, scratch is zero, the cursor is at the left marker and the work head is home. Space equals the peak already reached during initialization and is logarithmic in input length.

This loop emits no bits. Each pair stands for a block of cell values in the [numbered game](claim-numbering.md#state-and-action-order). The [claim row order](claim-numbering.md#ordered-claim-rows) is verified for the abstract consumer. The [challenge row proof](claim-numbering.md#ordered-challenge-rows) completes the abstract table order. See the [verification record](../PROGRESS.md#pair-traversal-checkpoint) for the executable check.

## Fixed-word output

[FixedOutput](../ATL/Complexity/FixedOutput.lean) compiles a fixed sequence of $L$ bits into $L+1$ control states. At each live label the instruction emits one bit and leaves both heads and every work cell unchanged. The last label is halted. The empty sequence starts there.

Suppose a preceding machine first halts at tick $b$ with output $p$. For every $j$ from zero through $L$, `chain_prefix` gives the output at tick $b+j$ as $p$ followed by the first $j$ bits of the fixed word. The theorem `chain_word` proves that the composite machine first halts at $b+L$ with exactly the previous peak space. These ticks belong to the mathematical transducer model.

The [game encoding](../ATL/Encoding/GameInput.lean) writes a positive header as one bit per unit followed by zero. Every instance of this reduction has two players and one atom. The first header is `110`, the second is `10`. The theorem `first_headers` starts with blank tape and reaches the first halt five ticks after [counter initialization](#initial-claim-counters), with output `11010` and the same register invariant and logarithmic space bound.

The theorem `split_stream` separates the [canonical output](../ATL/Complexity/ClaimAccess.lean) into three parts.

| Part | Fields | Verified machine behavior |
|---|---|---|
| Fixed prefix | Player count and atom count | Emits the first five bits from blank tape |
| Input-dependent middle | State count, root index and all table rows | [All rows verified](#complete-reduction) |
| Fixed suffix | Encoded ATL query | The exact prefix is proved before appending the query |

The fixed emitter has to be chosen before the input is read. In particular, even though the root has index zero, its binary field width depends on the state count. A single fixed word cannot supply that field for all inputs. The [uniform machine](#complete-reduction) computes and emits one field at a time.

## Unary header output

[UnaryOutput](../ATL/Complexity/UnaryOutput.lean) writes a variable number of bits using a single control for a fixed register distance. A binary register holding $v$ supplies the number of ones. A final zero ends the field. For example, zero produces `0` and three produces `1110`. The zero case tests the general encoder even though the game has a positive state count.

The [countdown](../ATL/Complexity/ClaimInit.lean) tests the register and decrements it when positive. After each successful decrement the machine emits one and repeats. On the zero branch it emits zero and halts. Each invocation of the silent body adds one output tick. The $v+1$ output ticks exclude the work needed to read and update the register.

Given a valid tape, a full-width register to the left of the home marker and a preceding first halt at home, `header_run` proves that the next first halt has the old output followed by `putHeader v []`. The input cursor is unchanged, the work head returns home and peak work space stays equal. The register is cleared. By `clear_frame`, every cell outside its digits is unchanged.

For the reduction let $Q$ be the number of game states. The theorem `state_prefix` identifies the first $5+(Q+1)$ bits of the canonical word as `11010` followed by the unary header for $Q$. The machine theorem `state_header` requires exactly that five-bit starting output and a tape obtained by loading $Q$ in slot 3 of the initialized layout with time and address zero. Clearing slot 3 restores that original tape exactly. The [state count computation](#state-count) below supplies this input.

## State count

[StateCount](../ATL/Complexity/StateCount.lean) computes the third header from the existing clock. Let $H$ be the deadline, $C$ the number of possible cells and $D=C^3$ the number of triples. The [numbering](../ATL/Complexity/ClaimIndex.lean) reserves three special states, then lists claims and challenges over a circular tape of width $4(H+1)$. Thus

$$
Q=3+4(H+1)^2C+4H(H+1)D.
$$

The theorem `count_eq` factors this expression so that a single multiply-and-accumulate suffices after two affine operations.

$$
M=4(C+D)H+4C,\qquad Q=(M+3)+MH.
$$

| Operation | Time slot | Slot 3 | Deadline slot |
|---|---:|---:|---:|
| After the fixed headers | 0 | 0 | $H$ |
| Prepare the multiplier | $M$ | 0 | $H$ |
| Seed the accumulator | $M$ | $M+3$ | $H$ |
| Multiply and accumulate | 0 | $Q$ | $H$ |
| Emit the unary header | 0 | 0 | $H$ |

The address slot serves as temporary storage and returns to zero after each operation. The coefficients depend only on the source machine. The routine `affine_run` uses repeated increments and source-preserving additions. The bound $M\le M+3\le Q$ and the existing ceiling guarantee exact arithmetic. The theorem `load` proves that only the digits of slot 3 differ at the end of the silent computation.

The theorem `first_three` starts with blank tape. For one bank coefficient valid for every input, the machine first halts with exactly the first $Q+6$ bits of the canonical word. Both heads, the full work tape and peak space agree with initialization. This is a space guarantee. Repeated addition and unary emission can take many ticks.

This factorization implements the chosen game numbering. The root has value zero and occupies $\lfloor\log_2(Q-1)\rfloor+1$ bits.

## Binary root index

The [numbering](../ATL/Complexity/ClaimIndex.lean) assigns zero to the root. The [binary field](../ATL/Encoding/Fields.lean) must also accommodate the largest index $Q-1$. The game always has at least three states. For this range the number of significant bits of $Q-1$ is exactly

$$
d=\lfloor\log_2(Q-1)\rfloor+1.
$$

| States | Largest index in binary | Root field |
|---:|---|---|
| 7 | 110 | 000 |
| 8 | 111 | 000 |
| 9 | 1000 | 0000 |

[RootIndex](../ATL/Complexity/RootIndex.lean) uses the following steps.

1. Reload $Q$ into scratch slot 3 and subtract one. The unary header consumed the first copy. Recomputing it lets the two stages use the same scratch slot.
2. Move left from the home marker past the delimiter. The register stores the least significant digit first, so this direction visits the most significant digit first.
3. Skip leading zeros. From the first one onward emit one zero per digit, clearing the digits along the way. Return to the home marker without further output.

The theorem `zero_index` identifies the emitted zeros with the canonical encoding of index zero. The theorem `root_prefix` places them immediately after the three headers. Finally `before_rows` proves that one machine for all inputs at the chosen bank coefficient starts from blank tape and first halts with exactly the first $Q+6+d$ bits. Both heads, the entire work tape and peak work space agree with initialization.

Only the root is known to have index zero here. Successor fields in the rows must carry their actual index bits at the same width, including any leading zeros.

## Root row fields

The [game table](../ATL/Complexity/OwnerOrder.lean) lists states in index order. The first state is the root. Its label bit is zero because only Win carries the query atom. Player 0 chooses a tape address, a symbol and a machine control. Player 1 has one move at the root.

For deadline $H$, $n$ controls and $a$ extra work symbols, the address space has $4(H+1)$ positions. The alphabet includes the blank and both input bits. Hence the number of root choices is

$$
R=4(H+1)(3+a)n.
$$

| Field | Encoding | Length |
|---|---|---:|
| Label | `0` | 1 |
| Player 0 move count | $R$ ones followed by a zero | $R+1$ |
| Player 1 move count | `10` | 2 |

[RootRow](../ATL/Complexity/RootRow.lean) reuses the clock and the affine routine with coefficient $A=4(3+a)n$ to compute $AH+A$ in slot 3. The common ceiling includes $R$. Unary emission clears the slot, so the exact initialized tape is available again after the two move counts.

The theorem `split_stream` identifies the next part of the canonical word as the ordered list of binary successor indices. The theorem `before_successors` verifies the machine from blank tape up to that list. With $Q$ states and index width $d$, the output has length

$$
Q+6+d+(R+4).
$$

Both head positions, tape contents and peak work space agree with initialization. The first row still requires $R$ successor fields. The constant four here counts the label, the first delimiter and both bits of the second header in this encoding.

## Ordered root successors

[RootSuccessors](../ATL/Complexity/RootSuccessors.lean) identifies the next bits after the root move counts. Write $W=4(H+1)$ for the address count, $A=3+a$ for the alphabet size and $C=A(1+n)$ for the number of cells. Each move picks an address $i$, a symbol number $s$ and a control $q$. All three start at zero.

The [product numbering](../ATL/Complexity/Numbering.lean) assigns the move number

$$
u=An i + ns + q.
$$

The control varies fastest. The theorem `ordered` shows that visiting the three coordinates in this order enumerates exactly the increasing list of move numbers. The endpoints are zero and $WAn-1$ for any machine, whose start control witnesses $n>0$.

The [root transition](../ATL/Complexity/ClaimGame.lean) tests the proposed control. An accepting answer points to a claim at time $H$. Its cell has the selected symbol and a present control, so the control code is $1+q$. Code zero is reserved for an absent control. A negative or missing answer points to Lose, state 2. Thus `destination_number` gives

$$
v(i,s,q)=
\begin{cases}
3+WCH+Ci+(1+n)s+1+q & \text{if the answer is true},\\
2 & \text{otherwise}.
\end{cases}
$$

For example, with $H=1$, three controls and one extra symbol, let the answers in order be true, false and absent. The first six target indices are 132, 2, 2, 136, 2, 2. Both repeated entries are required because they represent different moves. With 33,027 states each field occupies 16 bits, giving 1,536 bits for 96 moves.

For $Q$ states and $R$ root moves the successor list has length $R\,\mathrm{indexWidth}(Q)$ bits. The theorem `visit_eq_bits` proves that the nested loops deliver these bits to any consumer in order. The theorem `after_root` identifies the resulting prefix of the canonical word. The machine from [RootRow](#root-row-fields) still halts just before this list. The [padded scanner](#padded-binary-emission) can emit each field once its marked value is available.

## Padded binary emission

A target $v<Q$ occupies exactly $d=\mathrm{indexWidth}(Q)$ bits. A scan that skips every leading zero would lose the width. [PaddedIndex](../ATL/Complexity/PaddedIndex.lean) places a one just above the field by storing $2^d+v$. This marker belongs to the work tape only.

| Bound | Target | Marked digits, high end first | Output |
|---:|---:|---|---|
| 1 | 0 | `10` | `0` |
| 8 | 0 | `1000` | `000` |
| 8 | 7 | `1111` | `111` |
| 9 | 2 | `10010` | `0010` |
| 9 | 8 | `11000` | `1000` |

The theorem `stored_form` identifies the digits of any register holding this number. In tape order they are the reversed field, then a one, then any unused zero padding. [DigitScan](../ATL/Complexity/DigitScan.lean) moves from high to low. Its output rule receives a flag indicating whether a significant digit has already been seen and the current digit. The marked rule ignores the first one and copies every subsequent digit. The root rule still emits zeros for all significant digits of the predecessor.

The theorem `append_index` proves exact append to an arbitrary prior output at the first halt. Both heads return to their entry positions and peak space stays equal. The register is consumed. In `from_scratch_slot`, slot 3 was zero before loading, so clearing recovers the complete initialized tape.

### Register capacity

If $Q<2^b$, then $d\le b$ and $2^d+v<2^{b+1}$. The theorem `capacity` starts with a uniform coefficient $c$ for the original ceiling. Increasing it to $c+1$ adds at least one digit even on empty input. For input length $m$ the enlarged register width is at most $3(c+1)\lfloor\log_2(m+2)\rfloor$.

This estimate concerns the register layout. The integrated construction below reserves the extra bit when choosing the bank. The rule and capacity estimate are implementation details of the reduction.

## Preparing the index marker

[ClaimCounters](../ATL/Complexity/ClaimCounters.lean) uses the common ceiling $2Q+R+D+3+W$, where $Q$ is the state count, $R$ the root menu size, $D$ the triple count and $W$ the circular width. Only the coefficient of $Q$ changed. This preserves polynomial growth. The bound is used to size registers and does not change any field in the output.

Let $b$ be the allocated register width and $d=\mathrm{indexWidth}(Q)$. The strict ceiling bound implies $2Q<2^b$, so $Q<2^{b-1}$. Hence $d\le b-1$ and every valid target $v$ satisfies

$$
2^d\le 2^d+v<2^{d+1}\le 2^b.
$$

The theorem `marked_fit` proves this for the same bank used by the prefix. [IndexMarker](../ATL/Complexity/IndexMarker.lean) prepares the leading one in three steps.

1. Reuse the root index computation to put $Q-1$ in slot 3. The three special states ensure this number is positive.
2. Use [ClockRound](../ATL/Complexity/ClockRound.lean) to fill all significant positions with ones, obtaining $2^d-1$.
3. Increment once. The result is $2^d$ with all lower digits clear. The capacity bound rules out overflow.

For example, both $Q=7$ and $Q=8$ produce `1000`. At $Q=9$ the result becomes `10000`. These examples show the significant digits with the high end first.

The theorem `before_target` starts on blank tape and uses one coefficient for every input to the fixed reduction. The output ends just after the two move counts in the root row. The input and work heads have returned to their initialized positions. Only slot 3 differs from the initialized tape and peak space equals the initializer's peak. A successor field still requires adding its target index and running the [padded scanner](#padded-binary-emission).

## First successor from blank tape

The first move has address, symbol index and control all zero. Control zero exists because the source machine has a start control. Its start control may have a different index. The test in [ClaimGame.step](../ATL/Complexity/ClaimGame.lean) asks whether the proposed control answers `some true`. Both `none` and `some false` lead to Lose, whose state number is 2.

[RootTarget.first_lose](../ATL/Complexity/RootTarget.lean) assumes exactly that the answer at zero differs from `some true`. After the [marker](#preparing-the-index-marker), zero copies of the clock and two increments give $2^d+2$. The bound comes from `IndexMarker.marked_fit` applied to the encoded Lose state. The scratch-slot scanner emits the padded index and restores every cell. At the first halt the input cursor is zero, the work head is at marker four and peak space equals the initializer's peak.

For $n$ controls and $a$ extra work symbols let $C=(3+a)(1+n)$, $H$ be the deadline and $W=4(H+1)$. For an accepting proposal at address $j$, symbol index $s$ and control $q$, [RootSuccessors.destination_number](../ATL/Complexity/RootSuccessors.lean) gives the index

$$
3 + WCH + Cj + (1+n)s + 1 + q.
$$

[RootChoice](../ATL/Complexity/RootChoice.lean) first adds the fixed part for a fixed move. It builds $WC=4CH+4C$ in the time slot and consumes that multiplier while accumulating $WCH$. The multiplier fits independently because even the claim block has $(H+1)WC$ entries. Each partial sum is bounded by the marked destination. The theorem `first` handles every answer at zero. The [fixed batch](../ATL/Complexity/RootBatch.lean) composes such routines for a prescribed number of complete groups within the width. This preserves the original peak. Choosing a different batch size for each word would fail the uniform machine requirement.

## Complete root row

[RootComplete.logSpace_prefix](../ATL/Complexity/RootComplete.lean) applies the project's `LogSpaceMap` predicate to the prefix of `encodeGame (instanceAt D k w)` ending immediately after the root row. The machine and coefficient depend on $D,k$ only. The proof uses the following layout.

| Slot | Role |
|---|---|
| 0, 1, 2 | Deadline, time and temporary address slots in the order determined by the exponent |
| 3 | Marked accumulator, cleared after each field |
| 4 | Live root address, also the inner home marker |
| 5 | Outer home marker and a newly allocated zero register |

The inner computation needs its own temporary address slot. Storing the live address there would violate its zero premise. [LiveTarget](../ATL/Complexity/LiveTarget.lean) instead prepares $2^d+WCH$ for accepting controls or $2^d$ otherwise. From marker five it adds $C$ copies of the live address and the fixed offset for an accepting destination, or just two for Lose. An output-producing call moves back to marker four, scans slot three and returns. Its exact word follows from the padded scanner. The finite control unrolls the symbol and control menus, including each repeated Lose field.

[OutputLoop](../ATL/Complexity/OutputLoop.lean) tracks exact bit concatenation across simulated transitions, branches, marker visits and restarts. The caller accounts for the initial position. Each segment bounds all subsequent heads. A frozen tick can be deleted when relabelling a local halt because it preserves the configuration and emits nothing.

[RootLoop.suffix_run](../ATL/Complexity/RootLoop.lean) uses $W-j$ as a decreasing proof measure. After each group the machine increments the address and tests for $W$ against the clock. It clears the excluded endpoint without emitting it. Starting at address zero restores the extended bank with the outer head at marker five.

Write $L=5+(Q+1)+d+(R+4)$, where $R=W(3+a)n$. The first cut is $L+d$ and the complete row ends at $L+Rd$. The theorem `prefix_lengths` checks both cuts against the independent full-game bit count. The second cut is strictly inside the word. With one control, no extra symbols, $H=1$ and an accepting control, $Q=1827$, $d=11$, $R=24$ and the targets run from 52 to 98 in steps of two.

The theorem `init_bound` recovers the physical boundary of the first five registers. A coarse asymptotic estimate alone would leave the next cells' contents unknown. The blank-outside-space lemma justifies allocation there. After this extension, the loop preserves the peak. For $m=|w|$ the whole run through the root uses at most

$$
(4+6(3c+2))\lfloor\log_2(m+2)\rfloor
$$

visited cells. This is a repository implementation result towards [MC-007](../THEOREM_CATALOGUE.md#model-checking). [AHK02 Thm. 5.2](../BIBLIOGRAPHY.md#ahk02) uses AND–OR reachability for the lower bound. [I81 Prop. 6](../BIBLIOGRAPHY.md#i81) gives the log-space completeness statement with a proof sketch. The [direct reduction](#complete-reduction) instead uses the source decider.

## Absorbing rows

[SinkRows](../ATL/Complexity/SinkRows.lean) extends the prefix through state IDs 1 and 2. In [ClaimGame.step](../ATL/Complexity/ClaimGame.lean), Win and Lose each return to themselves. Both players have one legal action. Each row therefore contains one successor, regardless of which player owns the state. Only Win carries the goal label.

| State | Label | Player 0 | Player 1 | Successor |
|---|---|---|---|---|
| Win | 1 | 10 | 10 | 1 in $d$ bits |
| Lose | 0 | 10 | 10 | 2 in $d$ bits |

Here $d$ is the same index width used for all states. Each menu encodes one in unary with a zero terminator. The fixed control emits the five leading bits. From marker five the writer visits marker four, recomputes the high bit, adds one or two and scans slot three. The marked state bound rules out overflow. The scan clears the slot and the return trip restores the outer work head.

The proof of `canonical` uses the actual row encoder. The theorem `split_stream` expands the ordered state list and exhibits the entire suffix, including the formula. Thus `exact_prefix` identifies both the take and the drop at the new cut. The remaining list starts with [claim ID 3](../ATL/Complexity/ClaimRows.lean), even at horizon zero.

For $Q=1827$ the root ends at bit count 2136. Each absorbing row adds 16 bits, giving a prefix of 2168 bits. In general `before_claims` adds $2(5+d)$ bits to the root cut and proves equality with the root tape and peak space. The input cursor remains at zero. The [resource predicate](../ATL/Complexity/WorkSpace.lean) now applies through both absorbing rows. The [next stages](#complete-reduction) use this boundary.

## First claim

[FirstClaim](../ATL/Complexity/FirstClaim.lean) starts at state ID 3. By the state numbering this is the claim at time zero and address zero proposing the cell with blank symbol and absent control. At address zero the initial machine has its head and thus a present start control. Even on the empty word, agreement on the symbol cannot compensate for disagreement on the control. This particular claim always goes to Lose. The next proposal, blank with control zero, can succeed if the input is empty and the start control is zero.

### Specification and implementation

The general time-zero identity `canonical` allows any board, address and proposed cell. Its label is false, its menus have sizes $T=C^3$ and 1, and all $T$ choices lead to the same sink. The choice of sink depends on equality with the seed. Keeping each occurrence matters because the binary format has one field per joint action. If $d$ is the state index width, the row contributes

$$
1+(T+1)+2+Td = T+4+Td
$$

bits. For one control, no extra work symbols and horizon one, $T=216$ and $d=11$. The 2,596 bits of state 3 extend the prefix from 2,168 to 4,764 bits.

The machine fixes the two menu headers and the label in finite control. The number of repetitions depends only on the source machine signature. It invokes the padded index routine separately for each successor, preserving the bank at marker five. The proof of `append_row` accepts either sink as a fixed parameter. The blank-tape theorem `after_first` supplies Lose using `mismatch` and leaves the tail of the claim list, all challenges and the formula. Its space peak equals that of the sink prefix.

The map `logSpace_prefix` covers the canonical word through ID 3. Later proposals need an actual decision about seed equality or the local rule. This construction establishes no running-time bound for a host-language simulation.

## Complete reduction

For each binary language in `InP`, choose its deterministic decider $D$ and exponent $k$ once. [ClaimGame.word_reduction](../ATL/Complexity/ClaimTable.lean) translates the computation into an explicit pointed game. The two players propose and challenge local computations. The single atom marks Win. At the root, the fixed formula ⟨⟨{0}⟩⟩F p holds exactly on accepted words. The remaining question is whether one finite control can print the entire encoding within the work-space budget for **every** input, including the empty word.

[ChallengeBlock.complete](../ATL/Complexity/ChallengeBlock.lean) constructs such a machine from blank tape. For input length $m$ its first halt has output exactly `encodeGame (instanceAt D k w)`. For some $c$ chosen before the input, the number of visited work cells is at most

$$
(4+6(3c+2))\lfloor\log_2(m+2)\rfloor.
$$

The final two stages leave the work tape and peak unchanged from the end of the claims. The input head returns to the left marker and the work head to marker five. The proof uses the actual first halt, including allocation, every scan and the final output.

### Table order and restoration

Write $W=4(H+1)$ for the circular width, $C$ for the number of possible cells and $T=C^3$ for the number of triples. The first three IDs are Root, Win and Lose. After the sinks, the machine emits the following blocks.

| Block | Outer counter | Inner order and successors |
|---|---|---|
| [Initial claims](../ATL/Complexity/SeedBlock.lean) | $0≤i<W$ | For each cell code, repeat Win or Lose for all $T$ actions. |
| [Later claims](../ATL/Complexity/ClaimBlock.lean) | $j=Wh+i$, $0≤j<HW$ | For each cell code at time $h+1$, visit all triples in code order. Triple $x$ leads to $3+(H+1)WC+Tj+x$ if its local update agrees, otherwise to Lose. |
| [Challenges](../ATL/Complexity/PremiseWriter.lean) | Same range, restarted at zero | For each triple, print the left, center and right claims at time $h$. A component with code $y$ at address $i'$ gives $3+C(Wh+i')+y$. |

[LiveProbe](../ATL/Complexity/LiveProbe.lean) copies the initial address into scratch and rescans the input once per address, restoring the tape and cursor before dispatch. [SeedRows.unique_hit](../ATL/Complexity/SeedRows.lean) identifies exactly one winning proposal. At address zero the starting control is present even on empty input. [SecondClaim](../ATL/Complexity/SecondClaim.lean) isolates ID 4, which wins precisely on empty input with start control zero. The full loop starts directly after Lose, so neither of the separately verified first two claims is duplicated.

[RootLoop.run_with](../ATL/Complexity/RootLoop.lean) factors emission from the stopping test. The loop requires a positive limit. [PairLimit](../ATL/Complexity/PairLimit.lean) proves positivity for the actual deadline and provides the $HW$ test. Cell and triple loops have fixed size for each decider. [PositiveTarget](../ATL/Complexity/PositiveTarget.lean) folds the local rule into the control and checks the marked destination against the register capacity before scanning.

[Residue](../ATL/Complexity/Residue.lean) detects a multiple of $W$ by counting down a copy. [PairRotate](../ATL/Complexity/PairRotate.lean) adds $W-1$ on a left wrap. For a right step it increments first, then subtracts $W$ on a boundary. This also handles the temporary value $HW$ at the very last address. After each side reference, the inverse shift and the frame equalities restore the entire tape. The challenge block finishes at counter zero. Appending the 23-bit query now has the exact prefix required by the encoder.

### Scope of the lower bound

[ChallengeBlock.writer and hard](../ATL/Complexity/ChallengeBlock.lean) discharge [hard_of_writer](../ATL/Complexity/ClaimSpace.lean). The map is total, preserves both acceptance and rejection and always produces a valid two-player turn-based instance with the same one-atom formula. This proves `PHard FixedLanguage` and `PHard (fun w => modelCheck w = true)` under the [word and reduction conventions](machine-choice.md#common-machine-interface). Hardness of the larger language uses the same range guarantee. Mere inclusion of languages would not suffice.

The target is the lower bound of [AHK02, Theorem 5.2](../BIBLIOGRAPHY.md#ahk02). This proof starts from the defining polynomial-time decider directly. It does not import [I81, Proposition 6](../BIBLIOGRAPHY.md#i81) or settle the alternative graph and circuit constructions. [FullDecision.membership](explicit-completeness.md) proves the matching upper bound on arbitrary binary words, with malformed words rejected. The [indexed upper bound](sparse-regions.md) remains a separate obligation.
