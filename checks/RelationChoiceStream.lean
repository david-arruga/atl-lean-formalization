import ATL.Encoding.RelationChoiceStream

namespace ATL.Checks.RelationChoiceStream
open Complexity ClaimGame Encoding Encoding.Listed.Relation.ChoiceGraph
open Rows Vertex

def sample : Machine 1 0 where
  start := 0
  answer _ := some true
  transition q s := ⟨q,s,.stay⟩

def rowBits {h : Nat} (v : Point 1 0 h) (w : Word) : Word :=
  (localRow (H := h) (fun l b => b :: l) sample w ([] : Word) ((numberedVertices 1 0 h).encode v)).reverse

def claim : Node 1 0 0 := .claim 0 0 ⟨.blank,some 0⟩
def testPin : Point 1 0 0 := pin claim (defaultChoice sample claim) false
def expectedPin (target : Nat) :=
  List.replicate 231 false ++ [true] ++ List.replicate (5199-232) false ++
    [true,false,true,false] ++ (List.range 14).reverse.map target.testBit

-- The first headed blank follows the headless cell and its 216 triples.
-- Its first tag has offset 12+2+216. The label coordinate is one higher.
-- Empty input reports a blank cell with the head. Either input bit refutes it.
#guard request testPin == some 0
#guard rowBits testPin [] == expectedPin 3
#guard rowBits testPin [false] == expectedPin 6
#guard rowBits testPin [true] == expectedPin 6

def trial {h : Nat} (v : Point 1 0 h) (w : Word) :=
  let X := sideGraph sample (sample.circle h w) true
  let i := (numberedVertices 1 0 h).encode v
  rowBits v w == row X i

#guard trial (h := 0) (.base .root false) []
#guard trial (h := 0) (.base .lose true) [true]
#guard trial (h := 0) (.ask .root (some (0,.blank,0))) []
#guard trial (h := 1) (.pin (.claim 1 0 ⟨.blank,none⟩)
  (⟨.blank,none⟩,⟨.blank,none⟩,⟨.blank,none⟩) true) [false]
#guard trial (h := 1) (.ask (.challenge 0 0
  (⟨.blank,none⟩,⟨.blank,none⟩,⟨.blank,none⟩)) (some Branch.left)) [true]

end ATL.Checks.RelationChoiceStream
