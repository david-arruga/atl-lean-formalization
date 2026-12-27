import ATL.Complexity.ATSAdaptiveClass
import ATL.Complexity.ATSOracleRoundsPhysical
import ATL.Complexity.ATSRoundWitnessProjection

/-! Characterization of polynomially many adaptive queries to an NP
language by the sequential verifier problem. The oracle in the reverse
direction is fixed before the input is chosen. It is allowed to depend
on the verifier and the witness exponent. -/
namespace ATL.Complexity
open Encoding

theorem ATSSequential.Verifiable.delta {L : Language}
    (h : ATSSequential.Verifiable L) : InDelta2P L := by
  obtain ⟨V,s,k,p,r⟩ := h
  obtain ⟨O,np,all⟩ := ATSRoundWitness.uniform p k
  exact ⟨O,np,ATSOracleRounds.physical (V:=V) (k:=k) (s:=s) (all s) r⟩

/-- Both sides describe languages on arbitrary binary words. -/
theorem InDelta2P.iff_sequential (L : Language) :
    InDelta2P L ↔ ATSSequential.Verifiable L :=
  ⟨InDelta2P.sequential,ATSSequential.Verifiable.delta⟩

theorem ATSSequential.projection_inDelta2P {V : Language} (h : InP V) (s k : Nat) :
    InDelta2P (ATSSequential.projection V s k) :=
  ATSSequential.Verifiable.delta ⟨V,s,k,h,fun _ => Iff.rfl⟩

/-- One oracle suffices for all round exponents, with a different
polynomial clock and a different finite controller for each exponent. -/
theorem InDelta2P.uniform {V : Language} (h : InP V) (k : Nat) :
    ∃ O : Word → Bool, InNP (fun u => O u = true) ∧ ∀ s,
      ATSOracleTape.DecidesWithin (ATSStack.Oracle.compile (ATSOracleRounds.program s)) O
        (ATSSequential.projection V s k) (ATSOracleRounds.exponent s) := by
  obtain ⟨O,np,all⟩ := ATSRoundWitness.uniform h k
  exact ⟨O,np,fun s => ATSOracleRounds.controller_decides
    (V:=V) (k:=k) (s:=s) (all s) (fun _ => Iff.rfl)⟩

end ATL.Complexity
