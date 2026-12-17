import ATL.Complexity.HardSound

/-! A finite serial witness uses one copy of each space-time point
per incoming tag. At positive time it branches to the three neighbours. -/
namespace ATL.Complexity.HardGraph
open HardNames HardLogic HardField HardAddress Circular

abbrev size (d : Nat) := (horizon d+1) * (width (horizon d) * 3)
abbrev Point (d : Nat) := Fin (horizon d+1) × Index (horizon d) × Tag

def ids (d : Nat) : Numbering (Point d) (size d) :=
  (Numbering.fin (horizon d+1)).prod ((Numbering.fin (width (horizon d))).prod ClaimGame.branches)

variable {n a : Nat} (M : Machine n a) (d : Nat) (w : List Bool)
local notation "H" => horizon d
local notation "N" => names n a d

def earlier (s : Point d) (t : Tag) : Point d :=
  (⟨s.1.val-1,by have := s.1.isLt; omega⟩,offset s.2.1 t,t)

def edge (s u : Point d) :=
  if s.1.val = 0 then s = u else ∃ t, earlier d s t = u

def labels (s : Point d) : Key n a d → Prop
  | .inl j => s.1.val.testBit j.val = true
  | .inr (.inl j) => s.2.1.val.testBit j.val = true
  | .inr (.inr (.inl t)) => s.2.2 = t
  | .inr (.inr (.inr x)) => M.circularRun H w s.1.val s.2.1 = x

def graph : Graph (Fin (size d)) (count n a d) where
  edge s u := edge d ((ids d).decode s) ((ids d).decode u)
  label s j := labels M d w ((ids d).decode s) ((numbering n a d).decode j)
  serial s := by
    by_cases z : ((ids d).decode s).1.val = 0
    · exact ⟨s,by simp [edge,z]⟩
    exact ⟨(ids d).encode (earlier d ((ids d).decode s) .center),by
      simp only [edge,if_neg z,Numbering.decode_encode]; exact ⟨_,rfl⟩⟩

variable (s : Fin (size d))
local notation "P" => Numbering.decode (ids d) s
local notation "G" => graph M d w

theorem time : Holds G s (N).time d (P).1.val := by
  intro j lt
  simp [graph,names,lt,labels]

theorem place : Holds G s (N).place (d+2) (P).2.1.val := by
  intro j lt
  simp [graph,names,lt,labels]

theorem tag (t : Tag) : (G).label s ((N).tag t) ↔ (P).2.2 = t := by
  simp [graph,names,labels]

theorem cell (x : Cell n a) :
    (G).label s ((N).cell x) ↔ M.circularRun H w (P).1.val (P).2.1 = x := by
  simp [graph,names,labels]

end ATL.Complexity.HardGraph
