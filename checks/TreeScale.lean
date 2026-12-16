import ATL.Complexity.TreeMeasured

/-! All players forced. The compiled X query does not inspect a
directory entry. Copying its explicit mask still takes linear time. -/
open ATL ATL.Complexity

def main : IO Unit := do
  let junk := fun i : Nat => 61+i
  let old : PrefixImage.Image := ⟨7,junk,junk,fun _ => junk⟩
  let t : MenuBanks.Table := fun _ => ⟨8,junk,junk⟩
  let mut last := 0
  for k in [1,2,4,8,16,32,64,128] do
    let d : SharedTable.Dense k 1 1 :=
      ⟨#v[Vector.replicate k ⟨1,by decide⟩],#v[#v[true]],#v[#[0]]⟩
    let some cache := MenuCache.build d t | throw (IO.userError "cache")
    let f : InputFormula k 1 := .next (Vector.replicate k false) (.atom 0)
    let time := 13+4*k
    let some b := TreeCompile.run old f time | throw (IO.userError "compile")
    let y : FetchDriver.Input k 1 1 := ⟨d,b,⟨junk,junk⟩,junk,junk,junk⟩
    let z := FetchDriver.enter y cache
    let query := MenuMeter.ticks (FetchDriver.machine y) 954 z
    let raw : TreeDriver.Data k 1 1 := ⟨d,⟨junk,junk⟩,junk,junk,junk⟩
    let total := time+1+query
    let some w := TreeDriver.run raw (.prepared cache) old f total | throw (IO.userError "clock")
    unless w 0 == 1 && w 1 == junk 1 && (last == 0 || last == query) &&
        (TreeDriver.run raw (.prepared cache) old f (total-1)).isNone &&
        (TreeCompile.run old f (time-1)).isNone do throw (IO.userError "difference")
    IO.println s!"players={k} compile={time} query={query} total={total}"
    last := query
