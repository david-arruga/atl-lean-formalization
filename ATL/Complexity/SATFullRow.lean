import ATL.Complexity.SATFullSweep

/-! The two restoring calls now decide the complete row predicate
on every reachable bank, including all eventuality claims. -/
namespace ATL.Complexity.SATFullRow
open Encoding SATCanvas SATLive SATBankTape
open SATLayerResult (W)
open SATLayerInterface (clean)
open DecisionLink DecisionSeq TypeElimination Voting

def machine := follow SATFullView.machine SATFullSweep.machine
def cost (n : Nat) := SATAdapterNext.cost n + SATFullSweep.budget n

variable (x : FormulaInput) (v p d : Word) (i : Fin (rows x v).length)
local notation "B" => List.length (encodeFormula x)
local notation "s" => clean (atRow x p v d)
local notation "r" => (rows x v)[i.val]

theorem call (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (cur : SATLiveChecks.Current x v d p i) :
    ∃ t ≤ cost B, Call machine (-3) s t (passes x.tree (rows x v) i) (-3) s := by
  obtain ⟨_,le,h⟩ := SATFullView.nextTest x v p d i pos reach cur
  have eq : passes x.tree (rows x v) i =
      (SATLiveChecks.next x v i && (SATIndex.positions x).reverse.all (SATFullClaims.atPos x v i)) := by
    apply Bool.eq_iff_iff.mpr
    rw [passes_iff,Bool.and_eq_true,SATFullClaims.agree x v i reach]
    rfl
  rw [eq]
  cases b : SATLiveChecks.next x v i <;> rw [b] at h
  · exact ⟨_,Nat.le_trans le (Nat.le_add_right ..),fail _ h⟩
  · obtain ⟨_,ht,z⟩ := SATFullSweep.call x v p d i pos reach cur
    exact ⟨_,Nat.add_le_add le ht,pass h z⟩

theorem bound (n : Nat) : cost n ≤ 2^(32*(n+2)^1) := by
  have hn : n ≤ 2^n := Nat.le_of_lt Nat.lt_two_pow_self
  have := SATDirectionClock.localCost n
  have := Nat.pow_le_pow_right (n := n+5) (by omega) (by decide : 6 ≤ 10)
  have := SATRegisterClock.grow n 10 (by decide)
  have := Nat.le_trans (SATBoundedClock.poly n) (Nat.pow_le_pow_right (n := 2)
    (by decide) (by omega : 10*n+48 ≤ 28*n+59))
  have one : SATFullSweep.cost n ≤ 2^(28*n+60) := by
    rw [show 28*n+60 = 28*n+59+1 by omega,Nat.pow_succ 2]
    unfold SATFullSweep.cost SATFullNode.cost
    omega
  have t := Nat.mul_le_mul hn one
  rw [← Nat.pow_add] at t
  have p := SATAdapterClock.bound n
  rw [Nat.pow_one,Nat.mul_add,show 30*2 = 60 by rfl] at p
  rw [Nat.pow_one,Nat.mul_add]
  have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : n+(28*n+60) ≤ 30*n+60)
  have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 28*n+59 ≤ 30*n+60)
  apply Nat.le_trans _ (Nat.pow_le_pow_right (n := 2) (by decide)
    (show 30*n+60+2 ≤ 32*n+32*2 by omega))
  rw [Nat.pow_add 2 _ 2]
  unfold cost SATFullSweep.budget
  omega

end ATL.Complexity.SATFullRow
