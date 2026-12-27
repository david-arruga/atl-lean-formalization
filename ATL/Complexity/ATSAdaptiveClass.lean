import ATL.Complexity.ATSAdaptiveHistory
import ATL.Complexity.ATSPairSATProjection

/-! Machine definitions for MC-011 on plain binary words. NP uses an
ordinary polynomial verifier and a bounded existential suffix. Delta₂P
allows any such language as the fixed oracle. The work tape, query
bandwidth and time accounting are those of ATSOracleTape. -/
namespace ATL.Complexity
open Encoding ATSVerifier.Family

abbrev InNP (L : Language) := Bounded.Verifiable L

def InDelta2P (L : Language) : Prop :=
  ∃ O : Word → Bool, InNP (fun q => O q = true) ∧
    ∃ n a d, ∃ T : ATSOracleTape.Table n a, ATSOracleTape.DecidesWithin T O L d

namespace InDelta2P
variable {L : Language}

theorem of_sat {n a d : Nat} {T : ATSOracleTape.Table n a} {O : Word → Bool}
    (exactSat : ATSService.Exact O) (run : ATSOracleTape.DecidesWithin T O L d) :
    InDelta2P L :=
  ⟨O,ATSPairSAT.oracle O exactSat,n,a,d,T,run⟩

/-- All hypothetical histories are covered by one ordinary polynomial
verifier. The existential bits refer only to the current oracle question. -/
theorem sequential (h : InDelta2P L) : ATSSequential.Verifiable L := by
  obtain ⟨O,⟨V,k,⟨e,m,c,M,dec⟩,spec⟩,n,a,d,T,run⟩ := h
  have b := ATSOracleTape.Adaptive.checks T d M e k O dec spec
  have v := ATSOracleTape.Adaptive.polynomial T d M e k dec
  exact ATSDialogue.verified _ O (ATSOracleTape.decides T O run) b v

/-- A reduction in the indexed cost model, unconditional on physical
printing. Its listed target is valid even on negative instances. -/
theorem indexed (h : InDelta2P L) :
    ∃ (n a : Nat) (M : Machine n a) (s k j r : Nat), ∀ w : Word,
      let t := ATSSequential.write M s k j w
      ATSSNSAT.Input.Legal t.out ∧ (ATSOnWords.Holds t.out ↔ L w) ∧
        t.out.length ≤ t.cost ∧ t.cost ≤ (w.length+2)^r :=
  ATSSequential.reduce (sequential h)

theorem reduces (h : InDelta2P L) (writer : ATSMachineTransfer.SequentialWriter) :
    HardWriter.Reduces L ATSOnWords.Holds :=
  ATSMachineTransfer.sequential (sequential h) writer

theorem legal_map (h : InDelta2P L) (writer : ATSMachineTransfer.SequentialWriter) :
    ∃ f, HardWriter.Timed f ∧ ∀ w,
      ATSSNSAT.Input.Legal (f w) ∧ (ATSOnWords.Holds (f w) ↔ L w) :=
  ATSMachineTransfer.sequential_map (sequential h) writer

end InDelta2P
end ATL.Complexity
