import ATL.Complexity.StrategicAnswer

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
    let driver := EvalPipeline.machine EvalPipeline.strategic input
    let mut z := EvalPipeline.State.preparing DenseTrace.start
    let mut ticks := 0
    let mut writing := 0
    let mut jobs := 0
    let mut localSteps := 0
    let mut calls := 0
    while !driver.halt z && ticks < StrategicPath.budget 64 16 16 input.code.size do
      match z with
      | .evaluating _ _ (.writing ..) => writing := writing+1
      | .evaluating _ _ (.running ..) => jobs := jobs+1
      | .evaluating _ _ (.point ..) => localSteps := localSteps+1
      | .evaluating _ _ (.fetch _) => calls := calls+1
      | _ => pure ()
      ticks := ticks+1
      z := driver.tick z
    let .projecting ⟨.done,_,mem⟩ := z | throw (IO.userError "timeout")
    unless calls == input.code.size+1 && writing == 3*(5*16+2) && mem.tmp 16 == 777 do
      throw (IO.userError "dispatch")
    unless (StrategicAnswer.run input (ticks-1)).isNone do throw (IO.userError "early result")
    for _ in [:64] do
      for j in [:16] do
        unless mem.tmp j == (chain || j == 15).toNat do throw (IO.userError "value")
    IO.println s!"chain={chain} ticks={ticks} jobs={jobs} local={localSteps} reads={64*16}"
