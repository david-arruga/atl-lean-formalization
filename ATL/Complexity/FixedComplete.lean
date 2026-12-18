import ATL.Complexity.FixedWriter

/-! Each positive player count determines a separate binary language.
The atom alphabet is still supplied by the formula header. -/
namespace ATL.Complexity.FixedComplete
open Encoding FixedDecision HardWriter
variable {r : Nat}

theorem reduction (pos : 0 < r) {L : Language} (h : InEXPTIME L) :
    LogSpaceReduces L (language r) := by
  obtain ⟨k,n,a,M,hm⟩ := HardReduction.semantic h
  exact ⟨FixedMask.target r M k,FixedWriter.writer r M k,
    fun w => (FixedMask.correct pos M k w).trans (hm w)⟩

theorem hard (pos : 0 < r) : Hard (language r) := by
  intro L h
  obtain ⟨f,writer,correct⟩ := reduction pos h
  exact ⟨f,ofSpace writer,correct⟩

theorem complete (pos : 0 < r) :
    InEXPTIME (fun w => fixedSAT r w = true) ∧ Hard (fun w => fixedSAT r w = true) :=
  ⟨membership r,hard pos⟩

theorem pipeline (pos : 0 < r) {L : Language} (h : InEXPTIME L) :
    ∃ f, LogSpaceMap f ∧ Timed f ∧ ∀ w, (fixedSAT r (f w) = true ↔ L w) ∧
      ∃ t ≤ cost r (f w).length, ∃ b,
        (machine r).FirstHalt (f w) t b ∧ (b = true ↔ L w) := by
  obtain ⟨f,writer,correct⟩ := reduction pos h
  refine ⟨f,writer,ofSpace writer,fun w => ?_⟩
  obtain ⟨t,le,b,halt,answer⟩ := decision r (f w)
  exact ⟨correct w,t,le,b,halt,answer.trans (correct w)⟩

end ATL.Complexity.FixedComplete
