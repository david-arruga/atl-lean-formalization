import ATL.Complexity.HardStep

/-! Disjoint finite atom blocks for time, circular position, incoming
branch tag and one-hot cell contents. Unused field indices are ignored. -/
namespace ATL.Complexity.HardNames
open HardLogic HardField HardAddress ClaimGame Numbering

structure Names (n a p : Nat) where
  time : Field p
  place : Field p
  tag : Tag → Fin p
  cell : Cell n a → Fin p

abbrev count (n a d : Nat) := d + (d+2 + (3 + cellCount n a))
abbrev Key (n a d : Nat) := Fin d ⊕ Fin (d+2) ⊕ Tag ⊕ Cell n a
def numbering (n a d : Nat) : Numbering (Key n a d) (count n a d) :=
  (fin d).sum ((fin (d+2)).sum (branches.sum (cells n a)))

def names (n a d : Nat) : Names n a (count n a d) :=
  let enc := (numbering n a d).encode
  let tag := fun t => enc (.inr (.inr (.inl t)))
  { time := fun i => if h : i < d then enc (.inl ⟨i,h⟩) else tag .center
    place := fun i => if h : i < d+2 then enc (.inr (.inl ⟨i,h⟩)) else tag .center
    tag := tag
    cell := fun x => enc (.inr (.inr (.inr x))) }

variable {α : Type} {k : Nat}
def enumerate (c : Numbering α k) := (List.finRange k).map c.decode

@[simp] theorem covers (c : Numbering α k) (x : α) : x ∈ enumerate c :=
  List.mem_map.mpr ⟨c.encode x,List.mem_finRange _,c.decode_encode x⟩

@[simp] theorem length (c : Numbering α k) : (enumerate c).length = k := by
  simp [enumerate]

end ATL.Complexity.HardNames
