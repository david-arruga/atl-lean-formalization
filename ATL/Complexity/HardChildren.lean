import ATL.Complexity.HardGraph

/-! Every noninitial point has exactly the required earlier
coordinates along each of its tagged edges. -/
namespace ATL.Complexity.HardChildren
open HardNames HardLogic HardField HardAddress HardTriple HardRules HardGraph Circular
variable {n a : Nat} (M : Machine n a) (d : Nat) (w : List Bool)
local notation "H" => horizon d
local notation "N" => names n a d
local notation "G" => graph M d w
variable (s : Fin (size d))
local notation "P" => Numbering.decode (ids d) s

theorem prior (pos : 0 < (P).1.val) (u : Fin (size d)) (h : (G).edge s u) :
    ∃ t, earlier d P t = (ids d).decode u := by
  change edge d P _ at h
  rwa [edge,if_neg (by omega)] at h

theorem clock (pos : 0 < (P).1.val) : sat G s (HardStep.clock (N).time d) := by
  apply (HardStep.clock_iff _ _ _ _ _ (time M d w s) pos).mpr
  intro u h
  obtain ⟨t,eq⟩ := prior M d w s pos u h
  have ht := time M d w u
  rw [← eq] at ht
  exact ht

theorem moves (pos : 0 < (P).1.val) : sat G s (movement N d) := by
  apply (movement_iff _ _ _ _ _ (place M d w s)).mpr
  intro t u h lab
  obtain ⟨b,eq⟩ := prior M d w s pos u h
  rw [tag,← eq] at lab
  change b = t at lab
  have hp := place M d w u
  rw [← eq,lab] at hp
  exact hp

theorem child (pos : 0 < (P).1.val) (t : Tag) :
    Has N G s t (M.circularRun H w ((P).1.val-1) (offset (P).2.1 t)) := by
  refine ⟨(ids d).encode (earlier d P t),?_,?_,?_⟩
  · simp only [graph,edge,if_neg (Nat.ne_of_gt pos),Numbering.decode_encode]
    exact ⟨t,rfl⟩
  · rw [tag,Numbering.decode_encode]; rfl
  · rw [cell,Numbering.decode_encode]; rfl

theorem localRule (pos : 0 < (P).1.val) : sat G s (localCheck M N) := by
  apply (local_iff ..).mpr
  intro x label
  rw [cell] at label
  refine ⟨_,_,_,?_,child M d w s pos .left,child M d w s pos .center,child M d w s pos .right⟩
  rw [← label]
  generalize (P).1.val = k at pos ⊢
  cases k with
  | zero => omega
  | succ k => rfl

end ATL.Complexity.HardChildren
