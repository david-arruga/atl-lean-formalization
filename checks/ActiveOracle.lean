import ATL.Complexity.ModelChecking

/-! Independent two-state oracle for the sparse interface. Prepare once
per game and drop every dense label and menu reference before queries. -/
open ATL ATL.Complexity

private def game (n : Nat) : SharedTable.Dense 2 2 2 :=
  ⟨Vector.replicate 2 (Vector.replicate 2 ⟨2,by decide⟩),
   #v[#v[true,false],#v[false,true]],
   Vector.ofFn fun s =>
    ((List.range 4).map fun j => if n.testBit (4*s.val+j) then 1 else 0).toArray⟩

private def force (n a : Nat) (p : Nat → Bool) (i : Nat) : Bool :=
  let v := fun j => p (n.testBit (4*i+j)).toNat
  match a with
  | 0 => v 0 && v 1 && v 2 && v 3
  | 1 => (v 0 && v 1) || (v 2 && v 3)
  | 2 => (v 0 && v 2) || (v 1 && v 3)
  | _ => v 0 || v 1 || v 2 || v 3

def main : IO Unit := do
  let junk := fun i : Nat => 123+i
  let mut count := 0
  let mut yes := 0
  for n in [:256] do
    let d := game n
    let some c := MenuCache.build d (fun _ => ⟨42,junk,junk⟩) | throw (IO.userError "timeout")
    let .done _ bank := WordPath.execute (LabelPack.machine d.labels)
        (LabelConvert.cost 2 2) (.load 0 0 junk)
      | throw (IO.userError "conversion")
    for a in [:4] do
      let m := Vector.ofFn fun i : Fin 2 => a.testBit i.val
      let b := Vector.ofFn fun i : Fin 2 => !(a.testBit i.val)
      for j in List.finRange 2 do
        let child : InputFormula 2 2 := .next b (.atom j)
        let p := force n (3-a) (fun s => s == j.val)
        for safe in [false,true] do
          let f : InputFormula 2 2 := if safe then .always m child else .until m (.atom j) child
          let old : PrefixImage.Image := ⟨9,junk,junk,fun _ => junk⟩
          let some image := TreeCompile.run old f (PrefixCompile.bound 2 f.decode.nodeCount)
            | throw (IO.userError "compiler")
          let data : ActiveSchedule.Input 2 2 2 := ⟨d.targets,c,bank,image,⟨junk,junk⟩⟩
          let some w := ActiveAnswer.evaluate data junk junk junk
            | throw (IO.userError "timeout")
          unless w 2 == junk 2 do throw (IO.userError "sentinel")
          for i in [:2] do
            let next := force n a p i
            let expected := if safe then p i && next else p i || (i == j.val && next)
            unless w i == expected.toNat do throw (IO.userError s!"mismatch {n} {a} {i} {j} {safe}")
            yes := yes+w i
            count := count+1
  IO.println s!"caches=256 queries={count/2} bits={count} yes={yes}"
