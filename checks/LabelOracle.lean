import ATL.Complexity.LabelBootAnswer
import ATL.Complexity.TreeMeasured

/-! Poison nested labels and menus after preparing a directory and flat bank, then compile each tree into dirty banks.
Run G and U with a nested
X for the complementary coalition. On two states a singleton target
can be forced from outside precisely when entry can be forced at once. -/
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
    let stale := {d with menus := Vector.replicate 2 (Vector.replicate 2 ⟨1,by decide⟩)}
    let bank := LabelConvert.run d.labels junk
    let dummy := {stale with labels := Vector.replicate 2 (Vector.replicate 2 false)}
    for a in [:4] do
      let m := Vector.ofFn fun i : Fin 2 => a.testBit i.val
      let b := Vector.ofFn fun i : Fin 2 => !(a.testBit i.val)
      for j in List.finRange 2 do
        let child : InputFormula 2 2 := .next b (.atom j)
        let p := force n (3-a) (fun s => s == j.val)
        for safe in [false,true] do
          let f : InputFormula 2 2 := if safe then .always m child else .until m (.atom j) child
          let raw : LabelTree.Data 2 2 2 := ⟨bank,dummy,⟨junk,junk⟩,junk,junk,junk⟩
          let old : PrefixImage.Image := ⟨9,junk,junk,fun _ => junk⟩
          let clock := 4*f.payloadBits (Encoding.indexWidth 2)+2+477*c.volume*f.decode.nodeCount
          let some w := LabelTree.run raw (.prepared c) old f clock
            | throw (IO.userError "timeout")
          unless w 2 == junk 2 do throw (IO.userError "sentinel")
          for i in [:2] do
            let next := force n a p i
            let expected := if safe then p i && next else p i || (i == j.val && next)
            unless w i == expected.toNat do throw (IO.userError s!"mismatch {n} {a} {i} {j} {safe}")
            yes := yes+w i
            count := count+1
  IO.println s!"caches=256 queries={count/2} bits={count} yes={yes}"
