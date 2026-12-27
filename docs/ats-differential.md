# Differential test for binary ATS decisions

27 December 2026 · [Results](atl27-01.md) · [Verification record](../sessions/20261226T231518-8d20de40.md)

This is an executable experiment outside the trusted proofs. It compares the [SAT-based procedure](../ATL/Complexity/ATSDecisionResult.lean) with the original expanding compiler followed by model checking. The experiment supplies its own SAT responder. It eliminates a variable after each decision, propagates units and tries both signs when needed. The formal theorems use their own verified SAT semantics and make no use of this responder.

Each row has two players and two states. A player's single proposal ranges over all four subsets of the states. There are 16 such rows plus four additional menu arrangements per state, including duplicates and an empty proposal. Each ordered row pair is tested against ten formulas. The first state is labelled and play starts at the second. For each of the 4,000 complete words, also test the deletion of the last bit and the addition of a final zero. These are 12,000 executions, with no assertion of distinctness.

| Outcome | Matching results |
|---|---:|
| Malformed | 8,000 |
| Invalid intersection | 3,190 |
| Valid and true | 414 |
| Valid and false | 396 |
| Mismatches | 0 |

The measured loop took 25.301 seconds in development. Running the code copied from this page against the final public build took 23.041 seconds and gave the same four counts. The comparison is a regression test, with no timing inference for other machines or inputs. To repeat it, run `lake build` on [75cecff2](https://github.com/david-arruga/atl-lean-formalization/commit/75cecff27ffed1b8823a8e0f3aec65b824e8923a), save the following block as `Probe04.lean` outside the source tree, and run `lake env lean --run /path/to/Probe04.lean` from the repository root.

```lean
import ATL.Complexity.ATSDecisionDomain
open ATL ATL.Encoding ATL.Encoding.Listed ATL.Complexity ATSDecision ATSClauses.Binary
abbrev D := List (List Lit)
def restrictTo (x : Lit) (f : D) : D :=
  f.filterMap fun c =>
    if c.contains x then none else some (c.filter fun y => y.1 != x.1)

def search : Nat → D → Bool
  | _, [] => true
  | 0, _ => false
  | n+1, f =>
    if f.any List.isEmpty then false else
    match f.find? (fun c => c.length == 1) with
    | some [x] => search n (restrictTo x f)
    | _ =>
      match f with
      | (x::_)::_ => search n (restrictTo x f) || search n (restrictTo (x.1,!x.2) f)
      | _ => false

def independent (w : Word) : Bool :=
  match (ATSClauses.Binary.parse w).out with
  | none => false
  | some g =>
    let f := g.map (fun c => [c 0,c 1,c 2].eraseDups)
    search (3*g.length+1) f

def sets : List (List (Fin 2)) := [[],[0],[1],[0,1]]
def menu (u v : List (Fin 2)) (b : Bool) : Row 2 1 2 :=
  ⟨#v[b],fun a => [if a.val == 0 then u else v],fun _ => Nat.succ_pos _⟩
def options (b : Bool) : List (Row 2 1 2) :=
  sets.flatMap fun u => sets.map fun v => menu u v b
def extra (b : Bool) : List (Row 2 1 2) :=
  [⟨#v[b],fun a => if a.val == 0 then [[0,0],[1]] else [[0,1]],by intro; split <;> decide⟩,
   ⟨#v[b],fun a => if a.val == 1 then [[0],[1],[1]] else [[0,1],[0,1]],by intro; split <;> decide⟩,
   ⟨#v[b],fun _ => [[0,0],[0]],fun _ => by decide⟩,
   ⟨#v[b],fun _ => [[0,1],[]],fun _ => by decide⟩]

def formulas : List (InputFormula 2 1) :=
  let v : InputFormula 2 1 := .atom 0
  let c := #v[true,false]
  let d := #v[false,true]
  [v,.neg v,.disj v (.neg v),.next c v,.next d v,.next #v[true,true] v,
   .next #v[false,false] v,.always c v,.until d (.neg v) v,.next c (.always d (.neg v))]

def main : IO Unit := do
  let start ← IO.monoMsNow
  let mut q := 0
  let mut left := 0
  let mut right := 0
  let mut yes := 0
  let mut no := 0
  for x in options true ++ extra true do
    for y in options false ++ extra false do
      for f in formulas do
        let s : Listed.Source := ⟨⟨2,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,1,
          fun i => if i.val == 0 then x else y,f⟩
        let w := Wire.encode s
        for u in [w,w.dropLast,w++[false]] do
          let a := result independent u
          let b := original u
          if a != b then throw (IO.userError s!"mismatch {q}, {repr a} / {repr b}")
          q := q+1
          match a with
          | .value true => yes := yes+1
          | .value false => no := no+1
          | .malformed => left := left+1
          | .invalid => right := right+1
    IO.println s!"{q} matched, malformed {left}, invalid {right}, true {yes}, false {no}, ms {(← IO.monoMsNow)-start}"
```
