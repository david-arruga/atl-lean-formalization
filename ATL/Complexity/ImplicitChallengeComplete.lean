import ATL.Complexity.ImplicitChallengeWriter

/-! Adaptive completeness under ordinary timed many-one reductions. One and the same output serves both syntactic conventions. -/
namespace ATL.Complexity.Implicit.Hard
open Encoding Guarded ATSClauses

theorem common {L : Language} (h : InDelta3P L) :
    ∃ f, HardWriter.Timed f ∧ ∀ w, (Wire.Holds (f w) ↔ L w) ∧ (Cells.Wide.Holds (f w) ↔ L w) := by
  obtain ⟨V,s,j,t,r⟩ := Sequential.sequential h
  obtain ⟨e,n,a,M,dec⟩ := t.complement_closed
  exact ⟨_,timed M s j e,reduction M dec r⟩

theorem complete :
    InDelta3P Wire.Holds ∧ ∀ L, InDelta3P L → HardWriter.Reduces L Wire.Holds := by
  refine ⟨Cells.membership,fun L h => ?_⟩
  obtain ⟨f,t,r⟩ := common h
  exact ⟨f,t,fun w => (r w).1⟩

theorem wideComplete :
    InDelta3P Cells.Wide.Holds ∧ ∀ L, InDelta3P L → HardWriter.Reduces L Cells.Wide.Holds := by
  refine ⟨Cells.Wide.membership,fun L h => ?_⟩
  obtain ⟨f,t,r⟩ := common h
  exact ⟨f,t,fun w => (r w).2⟩

end ATL.Complexity.Implicit.Hard
