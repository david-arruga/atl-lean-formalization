import ATL.Encoding.ListedRadixForward

/-! Compare the cursor with the reference enumeration, explicit unary
headers and both execution schedules. -/
namespace ATL.Checks.ListedRadix
open Encoding Encoding.Listed Encoding.Listed.Wire Encoding.Listed.Wire.Pull
open Schedule

def reader {k : Nat} (d : Fin k → Nat) : Read k 1 1 :=
  fun i =>
    let xs := List.replicate (d i+1) [(0 : Fin 1)]
    ((#v[true],⟨xs,by simp [xs]⟩),[(0,i.val)])

def three (a b c : Nat) := reader (k := 3) fun i =>
  if i.val = 0 then a else if i.val = 1 then b else c

theorem empty :
    Radix.prepare (reader (k := 0) (fun _ => 0)) = Radix.empty := by decide +kernel

theorem unequal :
    let b := Radix.prepare (three 1 0 2)
    b.prefixBits = [true,true,false,true,false,true,true,true,false] ∧
    b.log = [(0,0),(0,1),(0,2)] ∧ b.headerBits = 9 ∧ b.visits = 9 ∧
    b.alternatives = 6 ∧ b.product.items =
      [[0,0,0],[0,0,1],[0,0,2],[1,0,0],[1,0,1],[1,0,2]] := by decide +kernel

def test (a b c : Nat) :=
  let r := three a b c
  let t := Radix.prepare r
  let d := Radix.sizes r
  let old := viaVector 0 r
  let new := runRow 0 r
  let expected := (List.range (a+1)).flatMap fun i =>
    (List.range (b+1)).flatMap fun j =>
      (List.range (c+1)).map fun l => [i,j,l]
  t.product.items == expected && t.product == Path.build d &&
    t.prefixBits == putHeader (a+1) (putHeader (b+1) (putHeader (c+1) [])) &&
    t.log == [(0,0),(0,1),(0,2)] && t.headerBits == a+b+c+6 &&
    t.alternatives == a+b+c+3 && t.visits == t.headerBits &&
    t.product.levels == 3 && (Radix.nested (fun i => (d i,1))).2 == 6 &&
    old.2 == new.2 && old.1.2 == new.1.2 && old.1.1.bits == new.1.1.bits &&
    old.1.1.inspections == new.1.1.inspections && old.1.1.ok == new.1.1.ok

def counter (n : Nat) :=
  let t := Radix.drain n (Header.build n).digits
  t.1.map Arithmetic.number == (List.range n).reverse &&
    t.2 == (Header.build n).visits && Radix.writeOnes t.1 [true] == putHeader n [true]

/-- info: true -/
#guard_msgs in
#eval (List.range 6).all fun a => (List.range 6).all fun b =>
  (List.range 6).all (test a b)

/-- info: true -/
#guard_msgs in
#eval (List.range 258).all counter

end ATL.Checks.ListedRadix
