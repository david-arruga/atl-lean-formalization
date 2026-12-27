import ATL.Complexity.ATSFlagReverse
import ATL.Complexity.ATSFlagScanTables
import ATL.Complexity.ATSFlagMachine

/-! A flag stream has no unary or binary addresses. In each action
the alphabet describes a decision for every candidate, in order.
The producer still has to generate all these decisions physically. -/
namespace ATL.Complexity.ATSRetained
open Encoding ATSStack ATSPrintIndex ATSPrintDimensions ATSOracleTape
variable {n a : Nat} (M : Machine n a)

def flagInput : ATSPrintVisit.Track → Option Unit
  | .src => some ()
  | _ => none

theorem flagEntry (rs : List ATSFlagScan.Row) :
    ATSFlagScan.program.enter flagInput (fun _ => ATSFlagScan.bits rs) = ATSFlagScan.entry rs := by
  unfold Program.enter ATSFlagScan.entry
  congr 1
  funext i
  cases i <;> rfl

def seqRowsOfFlags (s k d : Nat) (w : Word) :=
  ATSFlagScan.sequential (levels M s k d w).game

def oneRowsOfFlags (k d : Nat) (w : Word) :=
  ATSFlagScan.clause (ATSClauses.CNF.translate (clauses M k d w))

theorem renderSeq (s k d : Nat) :
    ATSFlagScan.render ∘ seqRowsOfFlags M s k d = seqStream M s k d := by
  funext w
  rw [Function.comp_apply,seqRowsOfFlags,ATSFlagScan.sequential_eq,
    Flat.SequentialScan.exact_stream,seqStream]

theorem renderOne (k d : Nat) :
    ATSFlagScan.render ∘ oneRowsOfFlags M k d = oneStream M k d := by
  funext w
  rw [Function.comp_apply,oneRowsOfFlags,ATSFlagScan.clause_eq,Flat.ClauseScan.exact_stream,oneStream]

def SequentialFlags : Prop :=
  ∀ {n a : Nat} (M : Machine n a) (s k d : Nat),
    Generates s k (ATSSequential.exponent s k d)
      (single (ATSFlagScan.bits ∘ seqRowsOfFlags M s k d))

def BoundedFlags : Prop :=
  ∀ {n a : Nat} (M : Machine n a) (k d : Nat),
    Generates 0 k (ATSVerifier.Family.exponent k d)
      (single (ATSFlagScan.bits ∘ oneRowsOfFlags M k d))

end ATL.Complexity.ATSRetained
