import ATL.Encoding.RelationTheory

namespace ATL.Checks.RelationWords
open Encoding Encoding.Listed Relation

def one : Block.Positive := ⟨1,by decide⟩
def color (i : Nat) := #v[i.testBit 0,i.testBit 1]
def two : Block.Positive := ⟨2,by decide⟩

def row (x : Nat) (xs : List (List (Fin 1))) : Row 1 2 1 :=
  ⟨color x,fun _ => [0]::xs,by simp⟩

def sample (x y : Nat) (m : Bool) (xs ys : List (List (Fin 1))) : Instance :=
  ⟨⟨one,two,one,⟨0,one.property⟩,fun _ => row x xs⟩,#v[m],one,⟨0,one.property⟩,fun _ => row y ys⟩

def verify (z : Instance) (back : Bool) (expected : Option Bool) :=
  let w := pair.bits z
  let a := limited 1 w back
  a == meter w back && a.1 == expected && test w back == expected &&
    a.2 ≤ budget 1 w.length && (limited 0 w back).1 == none &&
    solve (reduce (lhs z)) (reduce (rhs z)) (selected z) back == expected

/-- info: true -/
#guard_msgs in
#eval (List.range 4).all fun x => (List.range 4).all fun y =>
  [false,true].all fun m => [false,true].all fun b =>
    verify (sample x y m [] []) b (some (x == y)) &&
    verify (sample x y m [[0,0],[0]] [[0]]) b (some (x == y)) &&
    verify (sample x y m [[]] []) b none && verify (sample x y m [] [[]]) b none

def fails (w : Word) :=
  [false,true].all fun b =>
    (meter w b).1 == none && (limited 1 w b).1 == none && test w b == none &&
    (pair.run w).2 ≤ w.length+1

def cuts (z : Instance) :=
  let w := pair.bits z
  (List.range w.length).all (fun n => fails (w.take n)) &&
    fails (w++[false]) && fails (w++[true]) && fails (w++w)

/-- info: true -/
#guard_msgs in
#eval cuts (sample 2 0 true [[0],[0,0]] []) && cuts (sample 0 0 false [] [[]])

def changeBit (w : Word) (n : Nat) :=
  w.take n ++ [!w[n]?.getD false] ++ w.drop (n+1)

def check (w : Word) :=
  match decode w with
  | none => fails w
  | some z =>
    pair.bits z == w && [false,true].all fun b =>
      let a := meter w b
      a.1 == test w b && a.2 ≤ budget z.left.players.val w.length &&
        limited z.left.players.val w b == a

/-- info: true -/
#guard_msgs in
#eval let w := pair.bits (sample 2 1 true [[0,0]] [[0]])
      (List.range w.length).all fun i => check (changeBit w i)

def copies (n : Nat) := sample 0 0 true (List.replicate n [0]) []

def hits (z : Instance) :=
  (test (pair.bits z) true, probes (lhs z) (rhs z) (selected z) true)

/-- info: [(some true, 2), (some true, 4), (some true, 10), (some true, 34)] -/
#guard_msgs in
#eval [0,1,4,16].map (hits ∘ copies)

end ATL.Checks.RelationWords
