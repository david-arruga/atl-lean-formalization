import ATL.Encoding.ListedDirectoryEndpoint

/-! Independent reference values for all coordinates through 16 by 16,
including empty dimensions and indices past the end. -/
namespace ATL.Checks.ListedDirectory
open Encoding Encoding.Listed.Wire.Pull Directory

def sample (q k : Nat) :=
  layout (fun i : Fin q => i.val) (fun i (j : Fin k) => (i.val,j.val))

theorem endpoints :
    access (sample 4 2) 0 0 = (some (0,0,0),8,2) ∧
    access (sample 4 2) 3 1 = (some (3,3,1),8,2) ∧
    access (sample 4 2) 0 2 = (none,0,0) ∧
    access (sample 4 2) 4 0 = (none,0,0) ∧
    access (sample 4 2) 16 0 = (none,0,0) := by decide +kernel

theorem empty :
    (sample 0 4).store.writes = 0 ∧
    (sample 4 0).store.writes = 4 ∧
    access (sample 4 0) 0 0 = (none,0,0) ∧
    access (sample 0 4) 0 0 = (none,0,0) := by decide +kernel

theorem carry :
    addr 3 7 1 = ([false,false,false],true,3) ∧
    addr 4 7 1 = ([false,false,false,true],false,4) ∧
    bits 8 = 4 := by decide +kernel

def checkShape (q k : Nat) : Bool :=
  let m := sample q k
  let size := q*(k+1)
  m.store.data.size == size && m.store.writes == size && m.store.advances == size &&
  m.base == q*k && construction q k == (size+q)*bits size &&
  (List.range (q+2)).all fun i => (List.range (k+2)).all fun j =>
    let ok := i < q && j < k
    let expected := if ok then some (i,i,j) else none
    fetch m i j == expected &&
      access m i j == (expected,if ok then 2*bits size else 0,if ok then 2 else 0)

def checkWidth (d : Nat) : Bool :=
  let cap := 2^d
  (List.range cap).all fun a => (List.range cap).all fun b =>
    let r := addr d a b
    r.1.length == d && Arithmetic.number r.1 == (a+b)%cap &&
      r.2.1 == decide (a+b ≥ cap) && r.2.2 == d

/-- info: true -/
#guard_msgs in
#eval (List.range 17).all fun q => (List.range 17).all (checkShape q)

/-- info: true -/
#guard_msgs in
#eval (List.range 9).all checkWidth

end ATL.Checks.ListedDirectory
