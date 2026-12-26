import ATL.Complexity.ATSSNSATEmitRow

/-! Complete model directory of the SNSAT reduction. This stage
writes neither the initial header nor the query. The clock uses
indexed access to the three literals of each clause and word
arithmetic on counters, independently of any truth assignment. -/
namespace ATL.Complexity.ATSSNSAT.Emit
open Encoding ATSClauses.Emit
variable {m n p : Nat} (x : Instance m n p)

/-- The outer scan forms each state once. Charge for the level and
clause iterators, the fixed table of eight patterns, constructing
and appending the blocks and the initial state count arithmetic. -/
def rows : Tape :=
  extra (64*((8*n+3)*p)+12) (sweep (row x) (states n p))

theorem rows_out :
    (rows x).out =
      ((Listed.Wire.row (players m p).length 2 (states n p).length
        (by decide)).directory (states n p).length).bits (directory x).row := by
  simp only [rows,extra,sweep_out,states_order x,List.flatMap_map,row_out]
  rfl

def tableCost (k d q w : Nat) := q*(2*rowCost k d q w+72)+16

theorem rows_cost {k d q w : Nat} (hk : m+p+1 ≤ k)
    (hd : n+p+2 ≤ d) (hs : (8*n+3)*p ≤ q) (hw : indexWidth ((8*n+3)*p) ≤ w) :
    (rows x).cost ≤ tableCost k d q w := by
  have sw := sweep_bound (row x) (states n p) (fun s _ => row_bound x s hk hd hs hw)
  rw [states_length] at sw
  have lim : ((8*n+3)*p)*(2*rowCost k d q w+72)+16 ≤ tableCost k d q w :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _
  apply Nat.le_trans _ lim
  change 64*((8*n+3)*p)+12 + (sweep (row x) (states n p)).cost ≤ _
  rw [Nat.mul_add ((8*n+3)*p)] at sw ⊢
  omega

/-- A pure polynomial follows by bounding the address width by q+1.
The preceding estimate keeps the actual logarithmic width. -/
def budget (m n p : Nat) :=
  let q := (8*n+3)*p
  tableCost (m+p+1) (n+p+2) q (q+1)

theorem rows_bound : (rows x).cost ≤ budget m n p := by
  apply rows_cost x (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
  unfold indexWidth
  have := Nat.log2_le_self ((8*n+3)*p-1)
  omega

theorem tableCost_mono {k d q w K D Q W : Nat} (hk : k ≤ K) (hd : d ≤ D)
    (hq : q ≤ Q) (hw : w ≤ W) : tableCost k d q w ≤ tableCost K D Q W := by
  have a : proposalCost q w ≤ proposalCost Q W :=
    Nat.add_le_add_right (Nat.mul_le_mul hq (by omega)) _
  have b : menuCost d q w ≤ menuCost D Q W :=
    Nat.add_le_add_right (Nat.mul_le_mul hd (by omega)) _
  have c : rowCost k d q w ≤ rowCost K D Q W :=
    Nat.add_le_add_right (Nat.mul_le_mul hk (by omega)) _
  exact Nat.add_le_add_right (Nat.mul_le_mul hq (by omega)) _

theorem budget_mono {M N P : Nat} (hm : m ≤ M) (hn : n ≤ N) (hp : p ≤ P) :
    budget m n p ≤ budget M N P := by
  have h : (8*n+3)*p ≤ (8*N+3)*P := Nat.mul_le_mul (by omega) hp
  exact tableCost_mono (by omega) (by omega) h (by omega)

end ATL.Complexity.ATSSNSAT.Emit
