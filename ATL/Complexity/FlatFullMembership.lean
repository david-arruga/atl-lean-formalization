import ATL.Complexity.FlatFullPhysical

/-! Upper bounds for both flat temporal grammars with power lengths 1, 3 and 2. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

open ATSPromise ATSPromise.Checked ATSRetained.Family

variable (R : Bool)

theorem quantify (w : Word) : language R w ↔
    ∃ x : Word, x.length = w.length+2 ∧ ∀ y : Word, y.length = (w.length+2)^3 →
      ∃ z : Word, z.length = (w.length+2)^2 ∧ verify R w x y z := by
  rw [← decide_iff]
  constructor
  · rintro ⟨s,x,l,h⟩
    refine ⟨x,l,fun y a => ?_⟩
    obtain ⟨z,d,g⟩ := h y a
    exact ⟨z,d,s,g⟩
  · rintro ⟨x,l,h⟩
    obtain ⟨_,_,s,_⟩ := h (List.replicate ((w.length+2)^3) false) (by simp)
    refine ⟨s,x,l,fun y a => ?_⟩
    obtain ⟨z,d,_,g⟩ := h y a
    exact ⟨z,d,g⟩

theorem membership : InSigma3P (language R) := by
  obtain ⟨V,b,h⟩ := onWords raw (physical R)
  refine ⟨V,1,3,2,b,fun w => ?_⟩
  rw [quantify,Nat.pow_one]
  apply exists_congr
  intro x
  apply and_congr_right
  intro l
  apply forall_congr'
  intro y
  apply forall_congr'
  intro a
  apply exists_congr
  intro z
  exact and_congr_right fun d => (h ⟨w,x,y,z,l,a,d⟩).symm

end ATL.Complexity.FlatSAT.Temporal
