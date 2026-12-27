import ATL.Complexity.ATSFlagTargets
import ATL.Complexity.ATSFlagRuns

/-! Composition from the nested decision bits to timed legal outputs.
Reading the flags, constructing unary destination fields and reversing
the accumulated output are all stack paths. -/
namespace ATL.Complexity.ATSRetained
open Encoding ATSStack ATSPrintIndex ATSPrintDimensions ATSOracleTape
variable {s k j : Nat}

theorem Generates.render {f : Word → List ATSFlagScan.Row}
    (h : Generates s k j (single (ATSFlagScan.bits ∘ f))) :
    Generates s k j (single (ATSFlagScan.render ∘ f)) := by
  apply (reverse_iff s k j _).mp
  apply h.pass ATSFlagScan.program flagInput .out 1000 2
  intro w
  refine ⟨ATSFlagScan.finish (f w),?_,rfl,rfl⟩
  change ATSFlagScan.program.Path
    (ATSFlagScan.program.enter flagInput (fun _ => ATSFlagScan.bits (f w))) _ _
  rw [flagEntry]
  exact ATSFlagScan.runs _

theorem SequentialFlags.stream (h : SequentialFlags) : SequentialStream := by
  intro n a T s k d
  rw [← renderSeq]
  exact (h T s k d).render

theorem BoundedFlags.stream (h : BoundedFlags) : BoundedStream := by
  intro n a T k d
  rw [← renderOne]
  exact (h T k d).render

theorem SequentialFlags.legal {L : Language} (h : SequentialFlags) (src : InDelta2P L) :
    ∃ f, HardWriter.Timed f ∧ ∀ w,
      ATSSNSAT.Input.Legal (f w) ∧ (ATSOnWords.Holds (f w) ↔ L w) :=
  SequentialStream.legal (SequentialFlags.stream h) src

theorem BoundedFlags.legal {L : Language} (h : BoundedFlags) (src : InNP L) :
    ∃ f, HardWriter.Timed f ∧ ∀ w,
      ATSOnWords.Promised (f w) ∧ (ATSOnWords.Pre (f w) ↔ L w) ∧
        (ATSOnWords.Holds (f w) ↔ L w) :=
  BoundedStream.legal (BoundedFlags.stream h) src

end ATL.Complexity.ATSRetained
