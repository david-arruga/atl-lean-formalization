import ATL.Encoding.ListedProjectComparison

namespace ATL.Checks.ListedProjectModel
open Encoding Encoding.Listed Encoding.Listed.Wire Encoding.Listed.Wire.Pull
open Project Forward

def grid (last : List (Fin 4)) : Source where
  players := ⟨2,by decide⟩
  atoms := ⟨2,by decide⟩
  states := ⟨4,by decide⟩
  start := 3
  rows i := {
    labels := #v[i.val == 0,i.val == 2]
    moves := fun a => if a = 0 then [[0,1],[2,3]] else [[0,2],last]
    positive := by intro a; split <;> simp }
  formula := .atom 1

def ring (q : Nat) : Source where
  players := ⟨1,by decide⟩
  atoms := ⟨1,by decide⟩
  states := ⟨q+1,by omega⟩
  start := ⟨q,Nat.lt_succ_self _⟩
  rows i := {
    labels := #v[i.val == 0]
    moves := fun _ => [[i],[⟨(i.val+1)%(q+1),by exact Nat.mod_lt _ (by omega)⟩]]
    positive := by intro; simp }
  formula := .atom 0

def check (x : Source) (w : Word) :=
  let v := frame.bits (prefixOf x) ++ w
  let t := Model.time x
  let m := Model.run (t-1) (Model.boot v)
  let z := Model.step m
  let a := z.2.result.reverse
  let target := Bare.bits (Bare.projectGame x.target)
  m.1 == .loop && z.1 == .done && z.2.field == w && a == target &&
    (Bare.readGame a).any (fun b => Bare.bits b.1 == a && b.2.isEmpty) &&
    Model.Reader.time x ≤ Model.budget (Model.source x).length (2^((Model.source x).length/4))

/-- info: true -/
#guard_msgs in
#eval [grid [1,3],grid [1,3,1],ring 0,ring 1,ring 2,ring 3,ring 4,ring 7,ring 8].all fun x =>
  [[],[true],[false,false,true],putTree x.formula []].all (check x)

/-- info: true -/
#guard_msgs in
#eval [[],[0,1],[2,3],[0,1,2,3]].all fun x =>
  let g := grid x
  (Model.run (Model.time g) (Model.boot (Model.source g))).1 == .fault

def inspect (x : Source) :=
  let w := Model.source x
  let t := Model.Reader.time x
  let m := Model.Reader.run (t-1) (Model.Reader.start w)
  let z := Model.Reader.tick m
  let a := z.body.tapes.result
  let v := Model.result x
  !Model.Reader.halt m && Model.Reader.halt z && a.head == v.length &&
    a.cells 0 == none && a.cells (a.head+1) == none &&
    (List.range v.length).all (fun i => a.cells ((i : Int)+1) == v[i]?)

/-- info: true -/
#guard_msgs in
#eval [ring 0,ring 1,ring 2].all inspect

end ATL.Checks.ListedProjectModel
