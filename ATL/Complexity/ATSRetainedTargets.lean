import ATL.Complexity.ATSRetainedSingle

/-! The two remaining producer targets in enumeration order.
Only the stream itself must be returned. Neither numeric counts
nor a marked row boundary are auxiliary outputs. -/
namespace ATL.Complexity.ATSRetained
open Encoding ATSStack ATSPrintIndex ATSPrintDimensions ATSOracleTape
variable {n a : Nat} (M : Machine n a)

def seqStream (s k d : Nat) (w : Word) :=
  Flat.SequentialScan.produce (levels M s k d w).game

def oneStream (k d : Nat) (w : Word) :=
  Flat.ClauseScan.produce (ATSClauses.CNF.translate (clauses M k d w))

theorem seqStream_eq (s k d : Nat) :
    seqStream M s k d = fun w => seqRows (levels M s k d w) := by
  funext w
  rw [seqStream,seqRows,← Flat.SequentialScan.exact_stream,Flat.streaming]

theorem oneStream_eq (k d : Nat) :
    oneStream M k d = fun w => oneRows (clauses M k d w) := by
  funext w
  rw [oneStream,oneRows,← Flat.ClauseScan.exact_stream,Flat.streaming]

theorem seqStream_length (s k d : Nat) (w : Word) :
    let j := ATSSequential.exponent s k d
    (seqStream M s k d w).length ≤ (w.length+2)^(degree n a j*5+10) := by
  rw [seqStream,← Flat.SequentialScan.exact_stream]
  exact Nat.le_trans (Nat.le_add_left ..) (sequential_table M s k d w)

theorem oneStream_length (k d : Nat) (w : Word) :
    let j := ATSVerifier.Family.exponent k d
    (oneStream M k d w).length ≤ (w.length+2)^(degree n a j*5+10) := by
  rw [oneStream,← Flat.ClauseScan.exact_stream]
  exact Nat.le_trans (Nat.le_add_left ..) (bounded_table M k d w)

def SequentialStream : Prop :=
  ∀ {n a : Nat} (M : Machine n a) (s k d : Nat),
    Generates s k (ATSSequential.exponent s k d) (single (seqStream M s k d))

def BoundedStream : Prop :=
  ∀ {n a : Nat} (M : Machine n a) (k d : Nat),
    Generates 0 k (ATSVerifier.Family.exponent k d) (single (oneStream M k d))

theorem SequentialStream.writer (h : SequentialStream) : ATSMachineTransfer.SequentialWriter := by
  apply Setup.sequential_writer
  intro n a T s k d
  apply seqSingle T s k d
  rw [← seqStream_eq]
  exact h T s k d

theorem BoundedStream.writer (h : BoundedStream) : ATSMachineTransfer.BoundedWriter := by
  apply Setup.bounded_writer
  intro n a T k d
  apply oneSingle T k d
  rw [← oneStream_eq]
  exact h T k d

theorem SequentialStream.legal {L : Language} (h : SequentialStream) (src : InDelta2P L) :
    ∃ f, HardWriter.Timed f ∧ ∀ w,
      ATSSNSAT.Input.Legal (f w) ∧ (ATSOnWords.Holds (f w) ↔ L w) :=
  src.legal_map h.writer

theorem BoundedStream.legal {L : Language} (h : BoundedStream) (src : InNP L) :
    ∃ f, HardWriter.Timed f ∧ ∀ w,
      ATSOnWords.Promised (f w) ∧ (ATSOnWords.Pre (f w) ↔ L w) ∧
        (ATSOnWords.Holds (f w) ↔ L w) :=
  ATSMachineTransfer.bounded_map src h.writer

end ATL.Complexity.ATSRetained
