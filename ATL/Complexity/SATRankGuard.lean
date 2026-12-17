import ATL.Complexity.SATRankReturn

/-! Compare the actual slot index with a finite-control constant.
Both answers restore the complete pair of rows and the source head. -/
namespace ATL.Complexity.SATRankGuard
open Encoding SATCanvas SATLocalRead SATSlotSite SATRankOrder SATSlotCoverage
open SATChildView SATSlotLogic SATRankCompare

def machine (exactly : Bool) (k : Nat) := SATRankReturn.wrap (test exactly k)
def budget (b k : Nat) := (k+1)*SATRankPrevious.budget b + 3*b+16

variable (x : FormulaInput) (a b : Ink) (i : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "pair" => pairTape (home x a) (home x b)

theorem call (lt : i < B) (exactly : Bool) (k : Nat) :
    Runs (machine exactly k) i pair (answer exactly k (rank x i)) (budget B k) := by
  obtain ⟨_,le,l,lo,hi,p⟩ := SATRankCompare.call x a exactly k i (by omega)
  exact (SATRankReturn.call x a b i _ _ _ l lo (by omega) p).raise (by unfold budget; omega)

theorem index (g : Bool) (h : active x i g = true) (j : Index x)
    (e : word x i g = request x j) (k : Nat) :
    Runs (machine true k) i pair (decide (k = j.val)) (budget B k) := by
  obtain ⟨l,u⟩ := SATLocate.bounds x i (marked x i (legal x i g h).1)
  have p := call x a b i (by omega) true k
  rw [SATRankIndex.index x i g h j e] at p
  exact p

theorem monotone (n k l : Nat) (le : k ≤ l) : budget n k ≤ budget n l := by
  have := Nat.mul_le_mul_right (SATRankPrevious.budget n) (Nat.succ_le_succ le)
  exact Nat.add_le_add_right (Nat.add_le_add_right this _) _

theorem bound (n k : Nat) : budget n k ≤ (k+1)*(16801*(n+5)^7) := by
  have h := SATLocalFilter.bound n
  have p : SATRankPrevious.price n ≤ SATLocalSweep.cost n := by
    have low : 1 ≤ SATLocalRead.price n := by unfold SATLocalRead.price; omega
    unfold SATRankPrevious.price SATLocalSweep.cost
    omega
  have u := Nat.mul_le_mul_left n p
  have small : 3*n+16 ≤ (k+1)*(3*n+16) := Nat.le_mul_of_pos_left _ (by omega)
  have cap : SATRankPrevious.budget n + (3*n+16) ≤ 16801*(n+5)^7 := by
    have v := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (n := n+5)
      (by omega) (by decide : 1 ≤ 7))
    rw [Nat.pow_one] at v
    unfold SATRankPrevious.budget
    rw [Nat.succ_mul]
    by_cases z : n = 0
    · subst n; decide
    have := Nat.le_mul_of_pos_left (SATLocalSweep.cost n) (by omega : 0 < n)
    unfold SATLocalSweep.budget at h
    omega
  have q := Nat.mul_le_mul_left (k+1) cap
  rw [Nat.mul_add] at q
  unfold budget
  omega

end ATL.Complexity.SATRankGuard
