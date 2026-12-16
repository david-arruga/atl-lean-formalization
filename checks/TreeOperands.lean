import ATL.Complexity.TreeMeasured

/-! Exchange the two atom payloads of strong U. On self-loops the
truth region is the goal, including at a false guard. The corrupted
image should instead return the original guard. -/
open ATL ATL.Complexity

def main : IO Unit := do
  let junk := fun i : Nat => 61+i
  let old : PrefixImage.Image := ⟨7,junk,junk,fun _ => junk⟩
  let t : MenuBanks.Table := fun _ => ⟨8,junk,junk⟩
  let mut changed := 0
  let mut instant := 0
  for a in [:4] do
    for g in [:4] do
      let d : SharedTable.Dense 1 2 2 :=
        ⟨Vector.replicate 2 #v[⟨1,by decide⟩],
         Vector.ofFn fun i => #v[a.testBit i.val,g.testBit i.val],#v[#[0],#[1]]⟩
      let some cache := MenuCache.build d t | throw (IO.userError "cache")
      for flag in [false,true] do
        let f : InputFormula 1 2 := .until #v[flag] (.atom 0) (.atom 1)
        let some b := TreeCompile.run old f 22 | throw (IO.userError "compile")
        let swapped := {b with data := fun i =>
          if i == 1 then b.data 2 else if i == 2 then b.data 1 else b.data i}
        let read := fun image =>
          let y : FetchDriver.Input 1 2 2 := ⟨d,image,⟨junk,junk⟩,junk,junk,junk⟩
          FetchDriver.run y (FetchDriver.enter y cache) (477*2*3)
        let some w := read b | throw (IO.userError "query")
        let some v := read swapped | throw (IO.userError "swapped query")
        for i in [:2] do
          unless w i == (g.testBit i).toNat && v i == (a.testBit i).toNat do
            throw (IO.userError "operand order")
          if w i != v i then changed := changed+1
          if w i == 1 && v i == 0 then instant := instant+1
  unless changed == 32 && instant == 16 do throw (IO.userError "insensitive test")
  IO.println s!"bits=64 changed={changed} falseGuardAtGoal={instant}"
