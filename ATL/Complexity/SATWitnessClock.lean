import ATL.Complexity.SATWitnessPass

/-! Aggregate budgets for two physical subroutines in one witness
table. Addressing, layer writes and the outer controller are separate. -/
namespace ATL.Complexity.SATWitnessClock
open Encoding SATLive SATChoices TypeElimination.Voting

variable (x : FormulaInput) (v : Word)
local notation "B" => List.length (encodeFormula x)
local notation "m" => List.length (slots x.tree)
local notation "r" => List.length (rows x v)

def probes := r * (r * (m+m+1)^x.players)
def budget := probes x v * (SATAdapterGuard.cost B + SATAdapterScan.scanCost B)

theorem width : r ≤ 2^(4*B) := by
  have sub {α : Type} (xs : List α) (w : Word) : (pick xs w).length ≤ xs.length := by
    induction xs generalizing w with
    | nil => simp [pick]
    | cons a xs ih =>
      cases w with
      | nil => simp [pick]
      | cons b w => cases b <;> simp [pick] <;> have := ih w <;> omega
  apply Nat.le_trans (sub (candidates x) v)
  rw [SATLive.size]
  exact Nat.pow_le_pow_right (by decide) (SATEnumerate.capacity x)

theorem count (pos : 0 < x.players) : probes x v ≤ 2^(10*B) := by
  have h := SATVoteDigits.bound ((SATInput.parse_iff (encodeFormula x) x).mpr ⟨rfl,pos⟩)
  rw [show 10*B = 4*B+(4*B+2*B) by omega,Nat.pow_add,Nat.pow_add]
  exact Nat.mul_le_mul (width x v) (Nat.mul_le_mul (width x v) h)

theorem bound (pos : 0 < x.players) : budget x v ≤ 2^(28*B+54) := by
  have h : SATAdapterGuard.cost B ≤ 2^(18*B+53) := by
    have := SATAdapterClock.guard B
    have := Nat.pow_le_pow_right (n := B+5) (by omega) (by decide : 8 ≤ 10)
    exact Nat.le_trans (by omega : SATAdapterGuard.cost B ≤ 137000*(B+5)^10)
      (Nat.le_trans (SATBoundedClock.poly B) (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [show 28*B+54 = 10*B+(18*B+53+1) by omega,Nat.pow_add,Nat.pow_succ]
  apply Nat.mul_le_mul (count x v pos)
  have := SATAdapterClock.scan B
  omega

end ATL.Complexity.SATWitnessClock
