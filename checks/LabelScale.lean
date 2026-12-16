import ATL.Complexity.LabelBootAnswer

/-! Distinguish the two columns using a nonsquare game. Measure
repeated occurrences, including the last tick of projection. -/
open ATL ATL.Complexity

def main : IO Unit := do
  let junk := fun i : Nat => i+31
  let t : MenuBanks.Table := fun _ => ⟨7,junk,junk⟩
  let old : PrefixImage.Image := ⟨7,junk,junk,fun _ => junk⟩
  for q in [1,3,8,16] do
    let d : SharedTable.Dense 1 q 2 :=
      ⟨Vector.replicate q #v[⟨1,by decide⟩],
        Vector.ofFn fun i => #v[i.val%2 == 0,i.val%2 == 1],
        Vector.ofFn fun i => #[i]⟩
    let raw : TreeDriver.Data 1 q 2 := ⟨d,⟨junk,junk⟩,junk,junk,junk⟩
    let a : InputFormula 1 2 := .atom 0
    let b : InputFormula 1 2 := .atom 1
    for (f,n) in [(a,1),(b,1),(.disj a a,2),(.disj b (.disj a b),3)] do
      let fuel := 1000*q+1000
      let base := MenuMeter.ticks (TreeDriver.machine raw (.dense t)) fuel
        (.building (TreeCompile.initial old f))
      let total := base+2*q*n+13*q+2
      let run := LabelBoot.run raw (.dense t) old f junk
      unless (run (total-1)).isNone do throw (IO.userError "early")
      let some w := run total | throw (IO.userError "late")
      for i in [:q] do
        let expected := n == 3 || (if f == b then i%2 == 1 else i%2 == 0)
        unless w i == expected.toNat do throw (IO.userError "result")
      IO.println s!"q={q} atoms={n} base={base} total={total}"
