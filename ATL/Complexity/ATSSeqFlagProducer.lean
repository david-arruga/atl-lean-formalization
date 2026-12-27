import ATL.Complexity.ATSSeqFlagTable

/-! Unconditional physical hardness for the listed formula target.
The oracle is used by the source class, never by the reduction. -/
namespace ATL.Complexity.ATSRetained
open Encoding ATSFlagScan

theorem sequentialFlags : SequentialFlags := by
  intro n a M s k d
  let j := ATSSequential.exponent s k d
  let C := Family.source s k j
  let H := fun w : Word => (w.length+2)^j
  let p := fun w : Word => (w.length+2)^s
  let v := fun w : Word => (w.length+2)^k
  have h : Family.Num C H := Family.input C (some ATSOracleTape.Setup.Axis.horizon)
  have r : Family.Num C p := Family.input C (some ATSOracleTape.Setup.Axis.rounds)
  have z : Family.Num C v := Family.input C (some ATSOracleTape.Setup.Axis.witness)
  have e : Family.Emit C id := Family.input C (some ATSOracleTape.Setup.Axis.word)
  have a := Family.Level.shared M h r z e
  exact (Family.source_iff _ _ _ _).mp (Family.Level.allRows a)

theorem adaptiveHard {L : Language} (h : InDelta2P L) :
    ∃ f, HardWriter.Timed f ∧ ∀ w,
      ATSSNSAT.Input.Legal (f w) ∧ (ATSOnWords.Holds (f w) ↔ L w) :=
  sequentialFlags.legal h

end ATL.Complexity.ATSRetained
