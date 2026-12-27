import ATL.Complexity.ATSPairSATMachine
import ATL.Complexity.ATSMachineTransfer
import ATL.Complexity.ATSService

/-! The concrete binary three-literal SAT language is a bounded
projection of a physical polynomial-time decider. Certificates of
exactly the query length suffice, and any extra padding is ignored.
The last reduction still needs the target writer. -/
namespace ATL.Complexity.ATSPairSAT
open Encoding ATSVerifier.Family ATSClauses

theorem sound (w z : Word) (h : language (pair w z)) : Binary.Yes w := by
  rw [language,check_pair] at h
  exact ATSSAT.sound _ _ h

theorem witness (w : Word) (h : Binary.Yes w) :
    ∃ z : Word, z.length = w.length ∧ ∀ t : Word, language (pair w (z ++ t)) := by
  obtain ⟨z,l,e⟩ := ATSSAT.complete w h
  refine ⟨z,l,fun t => ?_⟩
  rw [language,check_pair,← l,List.take_left]
  exact e

theorem projected (w : Word) : Binary.Yes w ↔ Bounded.projection language 1 w := by
  constructor
  · intro h
    obtain ⟨z,l,e⟩ := witness w h
    exact ⟨z,by rw [Nat.pow_one,l]; omega,by simpa using e []⟩
  · rintro ⟨z,_,e⟩
    exact sound w z e

theorem exact_width (w : Word) : Binary.Yes w ↔ projection language 1 w := by
  constructor
  · intro h
    obtain ⟨z,l,e⟩ := witness w h
    exact ⟨z ++ [false,false],by simp [l],e _⟩
  · rintro ⟨z,_,e⟩
    exact sound w z e

theorem verifiable : Bounded.Verifiable Binary.Yes :=
  ⟨language,1,polynomial,projected⟩

theorem oracle (O : Word → Bool) (h : ATSService.Exact O) :
    Bounded.Verifiable (fun w => O w = true) :=
  ⟨language,1,polynomial,fun w => (h w).trans (projected w)⟩

theorem concrete : Bounded.Verifiable (fun w => ATSSAT.solve w = true) :=
  oracle ATSSAT.solve ATSSAT.solve_iff

theorem reduces (writer : ATSMachineTransfer.BoundedWriter) :
    HardWriter.Reduces Binary.Yes ATSOnWords.Pre :=
  ATSMachineTransfer.bounded verifiable writer

end ATL.Complexity.ATSPairSAT
