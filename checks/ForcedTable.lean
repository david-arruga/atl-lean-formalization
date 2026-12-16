import ATL.Complexity.SharedCosts

/-! A typed 64-player instance with one profile. Its single action
at each coordinate fixes the successor independently of the mask.
Compare whole vectors for a partial mask and both extremes. -/
open ATL.Complexity ATL.Encoding

def instanceFor (f : ATL.InputFormula 64 1) : GameInput where
  players := ⟨64,by decide⟩
  atoms := ⟨1,by decide⟩
  states := ⟨1,by decide⟩
  start := 0
  rows _ := ⟨Vector.replicate 1 true,fun _ => ⟨1,by decide⟩,fun _ => 0⟩
  formula := f

def main : IO Unit := do
  let mut count := 0
  for c in [Vector.replicate 64 true,Vector.replicate 64 false,
      Vector.ofFn (n := 64) fun i => i.val%2 == 0] do
    let a : ATL.InputFormula 64 1 := .atom 0
    for f in [ATL.InputFormula.next c a,.always c a,.until c (.neg a) a,.until c a (.neg a)] do
      let x := instanceFor f
      let u := SharedTable.dense x
      let some [v] := SharedSchedule.execute u x.formula | throw (IO.userError "execution")
      unless v == SparseEval.eval x x.formula && v == (RegionEval.eval x x.formula).bits &&
          v[x.start.val] == x.check do throw (IO.userError "disagreement")
      count := count+1
  IO.println s!"typed={count}"
