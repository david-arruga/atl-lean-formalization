import ATL.Complexity.ATSAdaptiveEquivalence
import ATL.Complexity.ATSAdaptiveOracle
import ATL.Complexity.ATSAdaptiveFlip

namespace ATL.Complexity.ATSOracleTape.ClassTests
open Encoding

/- The controller construction works for zero exponent (one round)
and for an oracle whose truth set is complemented at the output. -/
example (L : Language) :
    ATSSequential.Verifiable L ↔ InDelta2P L := (InDelta2P.iff_sequential L).symm

example (k : Nat) :
    InDelta2P (ATSSequential.projection ATSPairSAT.language 0 k) :=
  ATSSequential.projection_inDelta2P ATSPairSAT.polynomial 0 k

example : ATSSequential.Verifiable (complement ATSClauses.Binary.Yes) :=
  (InDelta2P.of_inNP ATSPairSAT.verifiable).complement_closed.sequential

example (k : Nat) :
    ∃ O : Word → Bool, InNP (fun u => O u = true) ∧ ∀ s,
      DecidesWithin (ATSStack.Oracle.compile (ATSOracleRounds.program s)) O
        (ATSSequential.projection ATSPairSAT.language s k) (ATSOracleRounds.exponent s) :=
  InDelta2P.uniform ATSPairSAT.polynomial k

example (L : Language) (h : InDelta2P L) (p : ATSMachineTransfer.SequentialWriter) :
    HardWriter.Reduces L ATSOnWords.Holds := h.reduces p

end ATL.Complexity.ATSOracleTape.ClassTests
