import ATL.Complexity.ATSPrintDimensionsFinal
import ATL.Complexity.ATSPrintIndexTables

/-! Bounds with the actual retained table and the dependent lengths
of the state and player lists. Both apply at the output of the
verified setup with no additional dimension or menu premises. -/
namespace ATL.Complexity.ATSPrintDimensions
open Encoding ATSPrintIndex ATSVerifier.Family
variable {N D m n p a : Nat}

theorem Fits.table_seq (h : Fits ((N+2)^D) m n p ((8*n+3)*p))
    (x : ATSSNSAT.Instance m n p) (pos : 0 < p) :
    Final.cost (ATSSNSAT.players m p).length 2 (ATSSNSAT.states n p).length (n+p+2) p +
      (tableInput (ATSSNSAT.directory x).row).length ≤ (N+2)^(D*5+10) := by
  apply Nat.le_trans (Nat.add_le_add (Nat.le_refl _) (table_bound _ (Sequential.fits x)))
  rw [ATSSNSAT.players_length,ATSSNSAT.states_length]
  exact h.cost_seq pos

theorem Fits.table_bnd (h : Fits ((N+2)^D) m n 1 (8*n+1))
    (x : ATSClauses.Instance m n) :
    Final.cost (ATSClauses.players m).length 1 (ATSClauses.states n).length (n+2) 0 +
      (tableInput (ATSClauses.row x)).length ≤ (N+2)^(D*5+10) := by
  apply Nat.le_trans (Nat.add_le_add (Nat.le_refl _) (table_bound _ (Clauses.fits x)))
  rw [ATSClauses.players_length,ATSClauses.states_length]
  exact h.cost_bnd

theorem sequential_table (M : Machine n a) (s k d : Nat) (w : Word) :
    let j := ATSSequential.exponent s k d
    let x := levels M s k d w
    Final.cost (ATSSNSAT.players x.m x.p).length 2 (ATSSNSAT.states x.n x.p).length
      (x.n+x.p+2) x.p + (tableInput (ATSSNSAT.directory x.game).row).length ≤
        (w.length+2)^(degree n a j*5+10) :=
  (sequential M s k d w).table_seq (levels M s k d w).game (levels M s k d w).positive

theorem bounded_table (M : Machine n a) (k d : Nat) (w : Word) :
    let j := exponent k d
    let f := clauses M k d w
    let m := ATSClauses.CNF.variables f
    let c := ATSClauses.CNF.count f
    Final.cost (ATSClauses.players m).length 1 (ATSClauses.states c).length (c+2) 0 +
      (tableInput (ATSClauses.row (ATSClauses.CNF.translate f))).length ≤
        (w.length+2)^(degree n a j*5+10) :=
  (bounded M k d w).table_bnd (ATSClauses.CNF.translate (clauses M k d w))

end ATL.Complexity.ATSPrintDimensions
