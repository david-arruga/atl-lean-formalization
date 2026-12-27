import ATL.Complexity.ATSRetainedBank
import ATL.Complexity.ATSPrintDimensionsTable
import ATL.Complexity.ATSPrintIndexReductions

/-! The two final printers have no semantic side conditions. Their
inputs are retained unary data. The exponent is uniform in the word,
including empty inputs, unsatisfiable formulas and zero-length rows. -/
namespace ATL.Complexity.ATSRetained
open Encoding ATSStack ATSPrintIndex ATSOracleTape ATSPrintDimensions
variable {n a : Nat} (M : Machine n a)

def last (x : ATSSNSAT.Input.Data) : Fin x.p :=
  ⟨x.p-1,Nat.sub_lt x.positive (by decide)⟩

def seqBank (x : ATSSNSAT.Input.Data) :=
  Final.prepare ((ATSSNSAT.directory x.game).points.encode (.root (last x)))
    (ATSSNSAT.directory x.game).row x.p

def oneBank {i : Nat} (f : ATSClauses.CNF.Form i) :=
  Final.prepare (ATSClauses.encode none) (ATSClauses.row (ATSClauses.CNF.translate f)) 0

theorem seqPrint (s k d : Nat) (w : Word) :
    let j := ATSSequential.exponent s k d
    Join.Push (Final.machine true) Final.dst (seqBank (levels M s k d w))
      (Setup.bytes s k j (Setup.sequential M) w) ((w.length+2)^(degree n a j*5+10)) := by
  let x := levels M s k d w
  dsimp only
  rw [sequential_bytes,← (ATSSNSAT.compiled x.game x.positive).1]
  exact (Final.sequential x.game (last x)).mono
    (Nat.le_trans (Nat.le_add_right ..) (sequential_table M s k d w))

theorem onePrint (k d : Nat) (w : Word) :
    let j := ATSVerifier.Family.exponent k d
    Join.Push (Final.machine false) Final.dst (oneBank (clauses M k d w))
      (Setup.bytes 0 k j (Setup.bounded M) w) ((w.length+2)^(degree n a j*5+10)) := by
  dsimp only
  rw [bounded_bytes,← ATSClauses.Emit.write_eq]
  exact (Final.clause (ATSClauses.CNF.translate (clauses M k d w))).mono
    (Nat.le_trans (Nat.le_add_right ..) (bounded_table M k d w))

end ATL.Complexity.ATSRetained
