import ATL.Complexity.ATSPrintDimensionsCost

/-! One exponent covers the final stack printing charge and the
width of the retained table together. The smaller degree counts
the dimensions, excluding the cost of producing the table itself. -/
namespace ATL.Complexity.ATSPrintDimensions
open ATSPrintIndex
variable {N D m n p : Nat}

theorem promote (N D : Nat) :
    557*((N+2)^D)^5 ≤ (N+2)^(D*5+10) := by
  rw [Nat.pow_add (N+2) (D*5) 10,Nat.pow_mul,Nat.mul_comm 557]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (by decide : 557 ≤ 2^10)
    (Nat.pow_le_pow_left (by omega) _))

theorem Fits.cost_seq
    (h : Fits ((N+2)^D) m n p ((8*n+3)*p)) (pos : 0 < p) :
    let q := (8*n+3)*p
    Final.cost (m+p+1) 2 q (n+p+2) p +
      tableWidth (m+p+1) 2 q q (n+p+2) ≤ (N+2)^(D*5+10) := by
  have t := h.total
  have l := Nat.mul_pos (show 0 < 8*n+3 by omega) pos
  exact Nat.le_trans
    (ATSPrintDimensions.total (by omega) (by omega) (by omega) h.q (by omega) h.p) (promote N D)

theorem Fits.cost_bnd
    (h : Fits ((N+2)^D) m n 1 (8*n+1)) :
    let q := 8*n+1
    Final.cost (m+1) 1 q (n+2) 0 +
      tableWidth (m+1) 1 q q (n+2) ≤ (N+2)^(D*5+10) := by
  have t := h.total
  exact Nat.le_trans
    (ATSPrintDimensions.total (by omega) (by omega) h.p h.q (by omega) (Nat.zero_le _)) (promote N D)

end ATL.Complexity.ATSPrintDimensions
