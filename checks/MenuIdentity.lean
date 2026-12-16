import ATL.Complexity.MenuBatch

/-! Negative control for cache identity. Swapping the sole active
player leaves the volume, row lengths, labels and destinations unchanged.
Reusing the old directory still answers for the old game. -/
open ATL ATL.Complexity

private def game (owner : Nat) : SharedTable.Dense 2 2 1 :=
  ⟨Vector.replicate 2 (Vector.ofFn fun i : Fin 2 =>
     if i.val == owner then ⟨2,by decide⟩ else ⟨1,by decide⟩),
   #v[#v[false],#v[true]],#v[#[0,1],#[0,1]]⟩

def main : IO Unit := do
  let junk := fun i : Nat => i+71
  let mut changed := 0
  for owner in [:2] do
    let d := game owner
    let other := game (1-owner)
    let some cache := MenuCache.build d (fun _ => ⟨0,junk,junk⟩)
      | throw (IO.userError "timeout")
    for a in [:4] do
      let f : InputFormula 2 1 := .next (Vector.ofFn fun i => a.testBit i.val) (.atom 0)
      let y : NextDriver.Input 2 2 1 := ⟨other,RegionRoot.code f,⟨junk,junk⟩,junk,junk,junk⟩
      let some old := MenuReuse.run cache y (469*4*2) | throw (IO.userError "reuse")
      let some new := MenuAnswer.run (fun _ => ⟨0,junk,junk⟩) y (MenuClock.budget 2 2 4 2)
        | throw (IO.userError "fresh")
      for i in [:2] do
        unless old i == (a.testBit owner).toNat && new i == (a.testBit (1-owner)).toNat do
          throw (IO.userError "owner")
        if old i != new i then changed := changed+1
  unless changed == 8 do throw (IO.userError "insensitive test")
  IO.println s!"bits=16 changed={changed}"
