import ATL.Complexity.ATSCheckReplay
import ATL.Complexity.ATSBatchDecision

/-! MC-011. The binary algorithm needs SAT accuracy only on the
particular request sequence that it generates. A replacement can
even be wrong on every unasked word. No global promise on the
listed input is required. -/
namespace ATL.Complexity.ATSDecision
open Encoding ATSService ATSClauses
variable (a b : Oracle) (w : Word)

theorem replay (h : ∀ u ∈ queries a w, a u = b u) :
    accept a w = accept b w ∧ work a w = work b w ∧ queries a w = queries b w := by
  cases e : Listed.Wire.decode w with
  | none =>
    obtain ⟨d,f,g⟩ := failure a w e
    obtain ⟨i,j,k⟩ := failure b w e
    rw [d,f,g,i,j,k]
    exact ⟨rfl,rfl,rfl⟩
  | some x =>
    rw [(Listed.Wire.decode_iff ..).mp e] at h ⊢
    obtain ⟨d,f,g⟩ := success a x
    obtain ⟨i,j,k⟩ := success b x
    rw [f] at h
    obtain ⟨l,r,s⟩ := ATSCheck.replay a b x h
    rw [d,f,g,i,j,k,l,r,s]
    exact ⟨rfl,rfl,rfl⟩

def Accurate := ∀ u ∈ queries a w, a u = true ↔ Binary.Yes u

theorem local_decision (h : Accurate a w) :
    (accept a w = true ↔ ATSOnWords.Holds w) ∧
    work a w ≤ 768*(w.length+1)^4 ∧
    (queries a w).length ≤ w.length+w.length^3 := by
  have g : ∀ u ∈ queries a w, a u = ATSSAT.solve u := by
    intro u m
    exact Bool.eq_iff_iff.mpr ((h u m).trans (ATSSAT.solve_iff u).symm)
  obtain ⟨s,t,v⟩ := replay a ATSSAT.solve w g
  rw [s,t,v]
  exact ATSBatch.decision ATSSAT.solve ATSSAT.solve_iff w

theorem sized (u : Word) (m : u ∈ queries a w) :
    u.length ≤ bitCap w.length := by
  unfold queries at m
  split at m
  · contradiction
  · rename_i x e
    rw [(ATSDecode.parse_iff ..).mp e]
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    exact length_bound ..

end ATL.Complexity.ATSDecision
