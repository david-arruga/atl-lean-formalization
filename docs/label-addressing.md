# Flat label access in the indexed ATL evaluator

[Proof inventory](../THEOREM_CATALOGUE.md#flat-label-access) · [Verification](../PROGRESS.md#label-access-checkpoint) · [Previous schedule](formula-fetch.md)

## Why this step matters

[AHK02, Theorem 5.2](../BIBLIOGRAPHY.md#ahk02) measures time in joint transitions and formula size. [LMO08, §3.1](../BIBLIOGRAPHY.md#lmo08) treats explicit concurrent game structures separately from succinct presentations. Neither source specifies our banks or instruction counts. The earlier point program read a preselected column as a function of the state. To justify that interface we now supply the atom identifier, compute an address and charge the read. This matters when an input declares many atoms and a query uses only one.

Write q for states, p for declared atoms, k for players, m for joint transitions, N for constructor occurrences and A for atom occurrences including repeats. L is the formula payload in bits with the project's atom index width. All costs below are abstract ticks under the [mixed model](formula-fetch.md). They exclude binary parsing and physical allocation.

## One point call

[LabelBank](../ATL/Complexity/LabelBank.lean) requires precisely the qp live words, each equal to the corresponding Boolean converted to a natural number. State i and atom a select i·p+a. For i < q and a < p this lies below qp, and quotient and remainder recover both coordinates. Division and remainder define a mathematical view. The [program](../ATL/Complexity/LabelCode.lean) uses multiplication, addition and a key load. At fetch return the [scheduler](../ATL/Complexity/LabelSchedule.lean) intercepts tag zero before binding a column. The payload becomes argument e and p becomes argument n.

| Per state, on the continuing branch | Column | Flat |
|---|---:|---:|
| Test, compute output position, store, increment | 4 | 4 |
| Compute label address | 0 | 2 |
| Load one bit | 1 | 1 |

Three initial and three final instructions give 5q+6 and 7q+6. [LabelReturn.detail](../ATL/Complexity/LabelReturn.lean) proves both paths reach the specified stack push, including the identifier and truth banks. [LabelTraffic.loads](../ATL/Complexity/LabelTraffic.lean) separately counts decoded key loads. The counter equals the state cursor plus one between the load and the increment. It starts at zero and ends at q. This theorem concerns one call with the readiness preconditions. It does not instrument the generated C code.

## Composition and clocks

[LabelPhase](../ATL/Complexity/LabelPhase.lean) orders fetch, operand read and execution within each row. This prevents a second interception inside a reused non-atom segment. [LabelCount](../ATL/Complexity/LabelCount.lean) counts atoms left in the suffix of the reversed program. A repeated identifier is charged each time. For a valid game, formula, matching label bank and either dense entry or valid cache, [LabelTime.paired](../ATL/Complexity/LabelTime.lean) gives two terminating paths with the same emitted image, final projection file and memory. The output agrees with region evaluation and preserves every word from q onwards. [LabelTime.difference](../ATL/Complexity/LabelTime.lean) compares first halts, so unused fuel cannot obscure the difference.

| Starting point | Additional ticks over the corresponding column run | Sufficient clock |
|---|---:|---:|
| Stored formula and prepared game, flat labels | 2qA | 477mN |
| Syntax tree and prepared game, flat labels | 2qA | 4L+2+477mN |
| Syntax tree and dense game, flat labels | 2qA | 4L+2+4qk+485mN |
| Syntax tree and dense game, nested labels converted on entry | 2qA+5qp+3q+2 | 4L+4+4qk+485mN+5qp+3q |

The old upper estimates have room for the additional atom instructions. [LabelQuery](../ATL/Complexity/LabelQuery.lean) treats prepared images. [LabelAnswer](../ATL/Complexity/LabelAnswer.lean) proves satisfaction for tree calls, including a single prepared cache usable for every formula on the game. The inclusive word limit for these tree paths is Nq+N+8m+k+p+6+qp. This is a bound for checked operations. It neither counts allocated cells nor constrains untouched scratch.

## Starting without a flat bank

[LabelPackRow](../ATL/Complexity/LabelPackRow.lean) binds a source row by reference. A running destination cursor starts at ip. The row loop takes 5p+1 instructions. Dispatch and return add two ticks per row. After q rows one final test halts. [LabelConvert](../ATL/Complexity/LabelConvert.lean) gives first halt at q(5p+3)+1 and equality with the view on the entire bank. All addresses from qp onwards retain their original contents. The proof includes empty rows and zero rows, even though a game need not realise those parameters.

[LabelBootPath](../ATL/Complexity/LabelBootPath.lean) adds one handoff tick and takes the maximum of the tree limit and qp+q+p+1. [LabelBootAnswer](../ATL/Complexity/LabelBootAnswer.lean) relates the actual combined run on arbitrary scratch to satisfaction at every state. If conversion is shared, its cost can be separated using the reusable bank contract. A charge proportional to qp on every call cannot in general be absorbed into mN when p varies independently.

## Remaining obligations

The dense record still carries the original vectors. The flat branch reads the supplied bank. The [oracle diagnostic](../checks/LabelOracle.lean) intentionally supplies stale nested data after preparation to exercise this distinction. Its finite observations do not extend the semantic theorem to arbitrary inconsistent records.

At this stage MC-005 was partial. See the [subsequent indexed bound](ahk52.md). Controller steps include reference binding, stack manipulation and access to already reserved banks. The [compiler stack](compiler-stack.md) now has a sharp capacity bound. Concrete storage for its handles remains a separate refinement. A uniform cost argument must also cover the other banks and control transfers, and reconcile the chosen representation with the paper's size conventions. The [binary classification](explicit-completeness.md) has its own machine proof.

## Native access experiment

Lean's bank type is a function. A partially applied function need not memoise a completed conversion. In the generated C for [LabelOracle](../checks/LabelOracle.lean), Lean 4.33.1 allocates a closure for LabelConvert.run with four of five arguments supplied. The remaining argument is the requested address. The generated body starts the conversion when this argument arrives. The abstract conversion theorem counts one execution of LabelPack.machine. It does not bound the cost of evaluating this closure in native code.

To isolate that effect, repeat [the instrumentation procedure](formula-fetch.md#native-access-experiment) on LabelOracle. Count LabelPack.tick, LabelCode.start, LabelBank.view, FetchControl.column and its reduced-argument entry, and FetchControl.dispatch. In a separate temporary copy replace the binding of bank with the following code, keeping the query loop unchanged.

```lean
    let .done _ bank := WordPath.execute (LabelPack.machine d.labels)
        (LabelConvert.cost 2 2) (.load 0 0 junk)
      | throw (IO.userError "conversion")
```

This matches the terminal state once per game before entering the loop. Each conversion needs 27 ticks in the two-by-two fixture. There are 256 games, 4,096 queries, and 6,144 atom calls with two loads each.

| Diagnostic | LabelPack.tick | LabelCode.start | FetchControl.column | FetchControl.dispatch |
|---|---:|---:|---:|---:|
| [TreeOracle](../checks/TreeOracle.lean), column reference | 0 | 0 | 12,288 | 14,336 |
| LabelOracle, partial application | 331,776 | 6,144 | 0 | 8,192 |
| LabelOracle, match once | 6,912 | 6,144 | 0 | 8,192 |

The partial application made 27 × 12,288 conversion ticks. The explicit match made 27 × 256. The reduced-argument column counter agreed with the ordinary column counter in each run. These counters observe the same call at two entry points and must be kept separate. LabelBank.view recorded zero calls throughout. All three diagnostics agreed with the oracle on every bit.

For repeated native queries prefer the terminal-state match. [LabelBoot](../ATL/Complexity/LabelBoot.lean) already takes its bank from the terminal state in the combined machine. The factor of 48 here concerns one counter on these inputs. It gives no corresponding wall-time factor or general native complexity theorem.
