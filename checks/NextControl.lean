import ATL.Complexity.NextAnswer

/-! A chain of forced moves with three nested X instructions.
Count every live phase, including handoffs. Inspect the finished
bank repeatedly and check one tick below the first halt. -/
open ATL ATL.Complexity

def main : IO Unit := do
  let d : SharedTable.Dense 64 16 1 :=
    ⟨Vector.replicate 16 (Vector.replicate 64 ⟨1,by decide⟩),
     Vector.ofFn (fun i => #v[i.val == 15]),
     Vector.ofFn (fun i => #[⟨min 15 (i.val+1),by omega⟩])⟩
  let mask := Vector.ofFn fun i : Fin 64 => i.val%2 == 0
  let f : InputFormula 64 1 := .next mask (.next mask (.next mask (.atom 0)))
  let junk := fun _ : Nat => 777
  let input : NextDriver.Input 64 16 1 :=
    ⟨d,RegionRoot.code f,⟨junk,junk⟩,junk,junk,junk⟩
  let driver := NextDriver.machine input
  let mut z := NextDriver.State.preparing DenseTrace.start
  let mut setup := 0
  let mut dispatch := 0
  let mut writer := 0
  let mut core := 0
  let mut projection := 0
  let mut calls := 0
  let mut ticks := 0
  while !driver.halt z && ticks < NextDriverPath.budget 64 16 16 4 do
    match z with
    | .preparing _ => setup := setup+1
    | .evaluating _ _ (.writing ..) => writer := writer+1
    | .evaluating _ _ (.running _ _ v) =>
      core := core+1
      match v.pc with
      | .entry => calls := calls+1
      | _ => pure ()
    | .evaluating .. => dispatch := dispatch+1
    | .projecting _ => projection := projection+1
    | .failed => throw (IO.userError "bad handoff")
    ticks := ticks+1
    z := driver.tick z
  let .projecting ⟨.done,_,mem⟩ := z | throw (IO.userError "missing result")
  unless setup == 16*66+2 && dispatch == 6 && writer == 3*(5*16+2) &&
      core == 3*(1090+1) && projection == 5*16+4 && calls == 3 do
    throw (IO.userError s!"counts {setup} {dispatch} {writer} {core} {projection} {calls}")
  unless (NextAnswer.run input (ticks-1)).isNone do throw (IO.userError "early result")
  for _ in [:128] do
    for j in [:16] do
      unless mem.tmp j == (decide (12 ≤ j)).toNat do throw (IO.userError "lookup")
  IO.println s!"ticks={ticks} calls={calls} coreWithReturns={core} reads={128*16}"
