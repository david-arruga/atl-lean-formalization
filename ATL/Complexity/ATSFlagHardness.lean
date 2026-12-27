import ATL.Complexity.ATSSeqFlagProducer

/-! Promise-preserving physical hardness. Outside the specified
domains the two comparison languages are completely unrestricted. -/
namespace ATL.Complexity.ATSRetained
open ATSOnWords

theorem predecessorHard {K : Language} (agree : ∀ w, Promised w → (K w ↔ Pre w))
    {L : Language} (h : InNP L) : HardWriter.Reduces L K := by
  obtain ⟨f,t,r⟩ := boundedHard h
  exact ⟨f,t,fun w => (agree _ (r w).1).trans (r w).2.1⟩

theorem listedHard {K : Language}
    (agree : ∀ w, ATSSNSAT.Input.Legal w → (K w ↔ Holds w))
    {L : Language} (h : InDelta2P L) : HardWriter.Reduces L K := by
  obtain ⟨f,t,r⟩ := adaptiveHard h
  exact ⟨f,t,fun w => (agree _ (r w).1).trans (r w).2⟩

theorem totalPreHard {L : Language} (h : InNP L) : HardWriter.Reduces L Pre :=
  predecessorHard (fun _ _ => Iff.rfl) h

theorem totalListedHard {L : Language} (h : InDelta2P L) : HardWriter.Reduces L Holds :=
  listedHard (fun _ _ => Iff.rfl) h

end ATL.Complexity.ATSRetained
