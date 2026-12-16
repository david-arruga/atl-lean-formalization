import ATL.Complexity.IndexedAnswer

/-! Inspect the full schedule on a forced chain and on disconnected
loops. The guard fails at the goal. The goal still holds immediately. -/
open ATL ATL.Complexity

def main : IO Unit := do
  let mask := Vector.ofFn fun i : Fin 64 => i.val%2 == 0
  let objective : InputFormula 64 3 := .until mask (.atom 0) (.atom 2)
  let f : InputFormula 64 3 :=
    .neg (.disj (.always mask (.neg (.atom 2))) (.neg (.next mask objective)))
  let junk := fun _ : Nat => 777
  for chain in [false,true] do
    let d : SharedTable.Dense 64 16 3 :=
      ⟨Vector.replicate 16 (Vector.replicate 64 ⟨1,by decide⟩),
       Vector.ofFn (fun i => #v[i.val != 15,false,i.val == 15]),
       Vector.ofFn (fun i => #[if chain then ⟨min 15 (i.val+1),by omega⟩ else i])⟩
    let input : NextDriver.Input 64 16 3 :=
      ⟨d,RegionRoot.code f,⟨junk,junk⟩,junk,junk,junk⟩
    let driver := EvalPipeline.machine IndexedPath.indexed input
    let mut z := EvalPipeline.State.preparing DenseTrace.start
    let mut ticks := 0
    let mut writing := 0
    let mut jobs := 0
    let mut localSteps := 0
    let mut writes := 0
    let mut reads := 0
    let mut guards := 0
    let mut directory := 0
    let mut calls := 0
    while !driver.halt z && ticks < IndexedPath.budget 64 16 16 input.code.size do
      match z with
      | .evaluating _ _ (.writing _ _ _ r) =>
        writing := writing+1
        match r with
        | .walk _ _ _ keep v =>
          match WalkCode.code keep v.pc with
          | .save .key .. | .save .value .. => writes := writes+1
          | .load _ .item .. => reads := reads+1
          | .load _ .head .. | .load _ .degree .. => directory := directory+1
          | _ => pure ()
        | .read _ _ _ _ v =>
          match GuardCode.code v.pc with
          | .load _ .bits .. => guards := guards+1
          | _ => pure ()
        | .width _ _ _ _ _ v =>
          match WidthCode.code v.pc with
          | .load _ .head .. | .load _ .degree .. => directory := directory+1
          | _ => pure ()
        | _ => pure ()
      | .evaluating _ _ (.running ..) => jobs := jobs+1
      | .evaluating _ _ (.point ..) => localSteps := localSteps+1
      | .evaluating _ _ (.fetch _) => calls := calls+1
      | _ => pure ()
      ticks := ticks+1
      z := driver.tick z
    let .projecting ⟨.done,_,mem⟩ := z | throw (IO.userError "timeout")
    unless calls == input.code.size+1 && writing == 3*(20*16+2)+4*16 && mem.tmp 16 == 777 do
      throw (IO.userError "dispatch")
    unless (IndexedAnswer.run input (ticks-1)).isNone do throw (IO.userError "early result")
    unless writes == 192 && reads == 47 && guards == 16 && directory == 0 do
      throw (IO.userError "traffic")
    let some out := IndexedAnswer.run input ticks | throw (IO.userError "late result")
    for _ in [:64] do
      for j in [:16] do
        unless out j == mem.tmp j && mem.tmp j == (chain || j == 15).toNat do throw (IO.userError "value")
    IO.println s!"chain={chain} ticks={ticks} jobs={jobs} local={localSteps} writer={writing} stores={writes} successors={reads} guards={guards} directory={directory}"
