import ATL.Encoding.RelationSigned
import ATL.Model.ComplementTest

namespace ATL.Checks.Complement
open Encoding Encoding.Listed ATL.Encoding.Listed.Relation

def one : Block.Positive := ⟨1,by decide⟩
def two : Block.Positive := ⟨2,by decide⟩
def five : Block.Positive := ⟨5,by decide⟩

def row (v : Nat) (s : Fin 5) : Row 2 1 5 where
  labels := #v[s.val > 0 && v.testBit (s.val-1)]
  moves a := if s = 0 then
    if a = 0 then [[1,2],[3,4]] else [[1,3],[2,4]]
    else [[s]]
  positive _ := by split <;> try split
                   all_goals simp

def board (x : Nat) : Board two one 5 := ⟨0,row x⟩

def sample (x y : Nat) : Instance :=
  ⟨⟨two,one,five,⟨0,five.property⟩,row x⟩,#v[true,false],five,⟨0,five.property⟩,row y⟩

def outputs (x y : Nat) :=
  let w := pair.bits (sample x y)
  (Relation.test w false,Relation.test w true,Relation.compare w)

/-- info: (some true, some true, some false) -/
#guard_msgs in
#eval outputs 9 5

def flip (z : Instance) := fun i => !(selected z i)

def direct (n v : Nat) (col : Bool) :=
  let bits := [0,1]
  let hit := fun (x a b : Nat) => x.testBit (if col then 2*b+a else 2*a+b)
  bits.all fun a => bits.any fun b => bits.all fun i => bits.any fun j =>
    hit n a j == hit v b i

def trial (x y : Nat) :=
  let z := sample x y
  let d := signed (board x) (board y) (selected z) (flip z) 25
  RelationCheck.get d 0 0 == (direct x y false && direct y x true) &&
    RelationCheck.total d == 25*2*8*8

/-- info: true -/
#guard_msgs in
#eval (List.range 16).all fun x => (List.range 16).all (trial x)

end ATL.Checks.Complement
