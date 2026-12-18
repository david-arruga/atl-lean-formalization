import ATL.Complexity.ExactTape

/-! Reject malformed or zero-width sources before dropping any columns.
Empty support on a positive source yields a zero-width target, rejected
by the positive-player check of the supplied solver. -/
namespace ATL.Complexity.ExactPrepare
open Encoding DecisionLink DecisionSeq

abbrev machine := follow SATPrepare.machine ExactControl.machine
def cost (n : Nat) := SATPrepare.budget n + ExactRun.cost n

theorem rejected {w : Word} (h : SATInput.parse w = none) : tightSAT w = false := by
  cases e : decodeFormula w with
  | none => exact (invalid_rejected w e 0).2.2.1
  | some x =>
    obtain rfl := (decodeFormula_iff ..).mp e
    have z : x.players = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro pos
      rw [(SATInput.parse_iff ..).mpr ⟨rfl,pos⟩] at h
      cases h
    have le := x.tree.namedPlayers_length_le
    rw [tightSAT,onFormula_encode,InputFormula.checkTight,if_pos (List.isEmpty_iff.mpr
      (List.length_eq_zero_iff.mp (by omega)))]

theorem run (w : Word) :
    ∃ t ≤ cost w.length, ∃ l v,
      Call machine 0 (Machine.initialTape w) t (SATInput.parse w).isSome l v ∧
      ∀ x, SATInput.parse w = some x → l = 0 ∧ v = Machine.initialTape (encodeFormula x.tight) := by
  obtain ⟨t,le,l,v,c,h⟩ := SATPrepare.run w
  unfold cost
  cases e : SATInput.parse w with
  | none =>
    rw [e] at c
    exact ⟨_,Nat.le_trans le (Nat.le_add_right ..),_,_,fail _ c,by simp⟩
  | some x =>
    obtain ⟨rfl,rfl⟩ := h x e
    rw [e] at c
    obtain ⟨rfl,_⟩ := (SATInput.parse_iff ..).mp e
    obtain ⟨u,hu,q⟩ := ExactTape.call x
    exact ⟨_,Nat.add_le_add le hu,_,_,pass c q,by simp⟩

end ATL.Complexity.ExactPrepare
