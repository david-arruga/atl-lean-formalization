import ATL.Encoding.ListedProfileWitness

/-! Independent product order, boundary lookups and one-profile scaling. -/
namespace ATL.Checks.ListedProfiles
open Encoding Encoding.Listed Encoding.Listed.Wire Encoding.Listed.Wire.Pull

def radices (a b c : Nat) : Menus 3 :=
  fun i => ⟨(if i.val = 0 then a else if i.val = 1 then b else c)+1,Nat.succ_pos _⟩

theorem asymmetric :
    Path.build (radices 1 0 2) =
      ⟨[[0,0,0],[0,0,1],[0,0,2],[1,0,0],[1,0,1],[1,0,2]],13,12,3⟩ := by
  decide +kernel

theorem boundary :
    Path.seek [1,0,2] 0 = (some 1,1) ∧
    Path.seek [1,0,2] 2 = (some 2,3) ∧
    Path.seek [1,0,2] 3 = (none,3) ∧
    Path.build (fun i : Fin 0 => Fin.elim0 i) = ⟨[[]],1,0,0⟩ := by decide +kernel

def productTest (a b c : Nat) :=
  let t := Path.build (radices a b c)
  let expected := (List.range (a+1)).flatMap fun i =>
    (List.range (b+1)).flatMap fun j =>
      (List.range (c+1)).map fun l => [i,j,l]
  t.items == expected && t.actions == (c+1)+(b+1)*(c+1)+expected.length &&
    t.cells == t.actions+1 && t.levels == 3 &&
    t.items.all fun s => (List.range 4).all fun i =>
      Path.seek s i == (s[i]?,min 3 (i+1))

def scale (n : Nat) :=
  let w := encode (Path.single n)
  let a := Path.meter .direct w
  let k := n+1
  w.length == 6*k+11 && a == (⟨k,k,k⟩ : Path.Work) &&
    a == Path.meter .buffered w && a.extra == 5*k &&
    2*Path.projections .restart (Path.single n) == k*(k+1)

/-- info: true -/
#guard_msgs in
#eval (List.range 6).all fun a => (List.range 6).all fun b =>
  (List.range 6).all (productTest a b)

/-- info: true -/
#guard_msgs in
#eval (List.range 128).all scale

end ATL.Checks.ListedProfiles
