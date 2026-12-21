import ATL.Encoding.RelationChoiceSize

namespace ATL.Checks.RelationChoiceRows
open Complexity ClaimGame Encoding.Listed.Relation.ChoiceGraph Vertex

def sample : Machine 1 0 where
  start := 0
  answer _ := some true
  transition q s := ⟨q,s,.stay⟩

abbrev V (h : Nat) := Vertex (Choice (n := 1) (a := 0) (H := h))
def nextIds {h : Nat} (v : V h) :=
  let ids := numberedVertices 1 0 h
  ((sideGraph sample (sample.circle h []) false).next (ids.encode v)).map Fin.val

def tagBit {h : Nat} (v : V h) (j : Fin (entryCount 1 0 h+1)) :=
  color (tags 1 0 h) (label (arena sample (sample.circle h [])) v) j

-- The two starts differ. The first unindexed question has number 2.
#guard (sideGraph sample (sample.circle 0 []) false).start.val == 0
#guard (sideGraph sample (sample.circle 0 []) true).start.val == 1
#guard nextIds (h := 0) (.base .root false) == 2 :: (List.range 12).map (fun i => 83+3*i)
#guard nextIds (h := 0) (.base .root true) == (List.range 12).map (fun i => 83+3*i)
#guard nextIds (h := 0) (.pin .win () false) == [3]
#guard nextIds (h := 0) (.pin .lose () true) == [7]
#guard !tagBit (h := 0) (.base .lose false) 0 && tagBit (h := 0) (.base .lose true) 0
#guard tagBit (h := 0) (.pin .root (0,.blank,0) false) 1
#guard !tagBit (h := 0) (.pin .root (0,.blank,0) true) 2

def challenge : Node 1 0 1 :=
  .challenge 0 0 (⟨.blank,none⟩,⟨.blank,none⟩,⟨.blank,none⟩)

-- All three universal branches, and only the selected pin switches side.
#guard nextIds (.base challenge false) == [67767,67770,67773]
#guard nextIds (.base challenge true) == [67768,67771,67774]
#guard nextIds (.ask challenge (some Branch.center)) == [67767,67771,67773]

end ATL.Checks.RelationChoiceRows
