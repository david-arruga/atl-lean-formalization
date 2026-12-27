import ATL.Complexity.FlatTriple

/-! Tight flat next satisfiability is complete for the three-block polynomial class on raw binary words. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

open ATSPromise ATSPromise.Checked ATSRetained.Family

theorem quantify (w : Word) : language w ↔
    ∃ x : Word, x.length = w.length+2 ∧ ∀ y : Word, y.length = (w.length+2)^3 →
      ∃ z : Word, z.length = w.length+2 ∧ verify w x y z := by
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

theorem membership : InSigma3P language := by
  obtain ⟨V,b,h⟩ := onWords raw physical
  refine ⟨V,1,3,1,b,fun w => ?_⟩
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

theorem complete : InSigma3P language ∧ ∀ L, InSigma3P L → HardWriter.Reduces L language :=
  ⟨membership,fun _ => hardness⟩

end ATL.Complexity.FlatSAT
