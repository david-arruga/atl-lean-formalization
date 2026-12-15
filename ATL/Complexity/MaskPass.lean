import ATL.Complexity.MaskStencil

/-! Distribute or erase in two rounds. The second pass removes
temporary ink and leaves both symbol tracks exactly unchanged. -/
namespace ATL.Complexity.MaskPass
open Encoding PairCell PaintCell PaintBoard MaskStencil MenuLayout MaskStream
  DecisionLink DecisionSeq MaskRound

variable {k : Nat} (a : Board k) (w : Word)

def initial (m : Bits) := tape m (wheel a [] w) (data a)
def marks := pattern (top a) (fresh a.d) w

def machine (mode : Bool → Bool) :=
  follow (PaintLoop.machine false mode) (PaintLoop.machine true mode)

def cost (k D : Nat) := 2*(k*PaintLoop.unitCost k D)

theorem run (mode : Bool → Bool) (m t : Bits) (pos : 0 < k) (len : w.length = k)
    (target : flags t (top a) (fresh a.d) = w.map mode)
    (keep : ∀ j, ¬ (data a j = WidthPass.zero ∧ base a < j ∧ j ≤ top a) → m j = t j) :
    ∃ n ≤ cost k (width a.d), Call (machine mode) (top a) (initial a w m) n true
      (top a) (initial a w t) := by
  obtain ⟨u,l,p⟩ := PaintLoop.fullPass a false mode m t w len pos target
  obtain ⟨v,r,q⟩ := PaintLoop.fullPass a true mode t t w len pos target
  have start : state a false m t (top a) [] w = initial a w m := by
    funext j
    simp only [state,initial,tape,overlay]
    split
    · rename_i h
      rw [if_neg (by omega : ¬ top a < j),h.1]
      rfl
    · rfl
  have mid : state a false m t (base a) [] w = state a true t t (top a) [] w := by
    funext j
    simp only [state,overlay]
    split
    · rename_i h
      rw [if_pos h.2.1,if_neg (by omega : ¬ top a < j)]
      rfl
    · rename_i h
      rw [keep j h]
  have finish : state a true t t (base a) [] w = initial a w t := by
    funext j
    simp only [state,initial,tape,overlay]
    split
    · rename_i h
      rw [if_pos h.2.1,h.1]
      rfl
    · rfl
  rw [start,mid] at p
  rw [finish] at q
  exact ⟨_,by unfold cost; omega,pass p q⟩

theorem untouched (j : Int)
    (h : ¬ (data a j = WidthPass.zero ∧ base a < j ∧ j ≤ top a)) :
    marks a w j = clear j := by
  apply Bool.eq_false_iff.mpr
  intro e
  have p := support _ _ w (full a) j e
  rw [PaintBoard.size] at p
  exact h p

theorem install (pos : 0 < k) (len : w.length = k) :
    ∃ n ≤ cost k (width a.d), Call (machine id) (top a) (initial a w clear) n true
      (top a) (initial a w (marks a w)) := by
  apply run _ _ _ _ _ pos len _ (fun j h => (untouched a w j h).symm)
  rw [List.map_id]
  exact covers _ _ _ (by rw [MenuGeometry.length,len])

theorem erase (pos : 0 < k) (len : w.length = k) :
    ∃ n ≤ cost k (width a.d), Call (machine (fun _ => false)) (top a)
      (initial a w (marks a w)) n true (top a) (initial a w clear) :=
  run _ _ _ _ _ pos len (clean _ _ _ (by rw [MenuGeometry.length,len])) (untouched a w)

end ATL.Complexity.MaskPass
