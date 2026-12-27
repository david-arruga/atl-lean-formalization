import ATL.Complexity.ATSRetainedAssembly
import ATL.Complexity.ATSAdaptiveEquivalence

/-! MC-011. The remaining producer hypotheses ask for exactly two
source counts and a forward stream of labelled menus with unary
destinations. No binary address, output sentence, oracle answer or
truth decision occurs in either specification. -/
namespace ATL.Complexity.ATSRetained
open Encoding ATSStack ATSPrintIndex ATSPrintDimensions ATSOracleTape
variable {n a : Nat} (M : Machine n a)

def sequentialInput (s k d : Nat) (w : Word) :=
  let x := levels M s k d w
  seeds x.m x.n (seqRows x)

def boundedInput (k d : Nat) (w : Word) :=
  let f := clauses M k d w
  seeds (ATSClauses.CNF.variables f) (ATSClauses.CNF.count f) (oneRows f)

theorem sequentialSuffix (s k d : Nat)
    (h : Generates s k (ATSSequential.exponent s k d) (sequentialInput M s k d)) :
    Setup.Suffix s k (ATSSequential.exponent s k d) (Setup.sequential M) :=
  seqSuffix M s k d (assembleSeq (m:=fun w => (levels M s k d w).m)
    (n:=fun w => (levels M s k d w).n) (t:=fun w => seqRows (levels M s k d w))
    (e:=degree n a (ATSSequential.exponent s k d)) h (sequential M s k d))

theorem boundedSuffix (k d : Nat)
    (h : Generates 0 k (ATSVerifier.Family.exponent k d) (boundedInput M k d)) :
    Setup.Suffix 0 k (ATSVerifier.Family.exponent k d) (Setup.bounded M) :=
  oneSuffix M k d (assembleOne
    (m:=fun w => ATSClauses.CNF.variables (clauses M k d w))
    (n:=fun w => ATSClauses.CNF.count (clauses M k d w))
    (t:=fun w => oneRows (clauses M k d w))
    (e:=degree n a (ATSVerifier.Family.exponent k d)) h (bounded M k d))

def SequentialRows : Prop :=
  ∀ {n a : Nat} (M : Machine n a) (s k d : Nat),
    Generates s k (ATSSequential.exponent s k d) (sequentialInput M s k d)

def BoundedRows : Prop :=
  ∀ {n a : Nat} (M : Machine n a) (k d : Nat),
    Generates 0 k (ATSVerifier.Family.exponent k d) (boundedInput M k d)

theorem SequentialRows.writer (h : SequentialRows) : ATSMachineTransfer.SequentialWriter :=
  Setup.sequential_writer fun T s k d => sequentialSuffix T s k d (h T s k d)

theorem BoundedRows.writer (h : BoundedRows) : ATSMachineTransfer.BoundedWriter :=
  Setup.bounded_writer fun T k d => boundedSuffix T k d (h T k d)

theorem SequentialRows.legal {L : Language} (h : SequentialRows) (src : InDelta2P L) :
    ∃ f, HardWriter.Timed f ∧ ∀ w,
      ATSSNSAT.Input.Legal (f w) ∧ (ATSOnWords.Holds (f w) ↔ L w) :=
  src.legal_map h.writer

theorem BoundedRows.legal {L : Language} (h : BoundedRows) (src : InNP L) :
    ∃ f, HardWriter.Timed f ∧ ∀ w,
      ATSOnWords.Promised (f w) ∧ (ATSOnWords.Pre (f w) ↔ L w) ∧
        (ATSOnWords.Holds (f w) ↔ L w) :=
  ATSMachineTransfer.bounded_map src h.writer

end ATL.Complexity.ATSRetained
