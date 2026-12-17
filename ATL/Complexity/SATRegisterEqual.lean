import ATL.Complexity.SATRegisterLoop

/-! Equality with a tape parameter. The same transition function handles
all input lengths, addresses and target values. -/
namespace ATL.Complexity.SATRegisterEqual
open Encoding SATCanvas SATRegisterLoop SATRegisterTape SATRegisterPins SATRankOrder
open SATSlotLogic SATSlotCoverage SATSlotSite DecisionLink DecisionSeq

def machine : Test := ⟨_,follow setup (follow cycle exitTest)⟩
def budget (b : Nat) := (b+1)*price b + 5*b+36
def input (x : FormulaInput) (a b : Ink) (k : Nat) := tape x a b (target k)

variable (x : FormulaInput) (a b : Ink)
local notation "B" => List.length (encodeFormula x)

theorem call (i k : Nat) (lt : i < B) :
    Runs machine i (input x a b k) (decide (k = rank x i)) (budget B) := by
  obtain ⟨_,ha,start⟩ := begin_call x a b k i lt
  obtain ⟨_,hb,body⟩ := count x a b k i (by omega)
  obtain ⟨_,hc,last⟩ := cleanup x a b k i (by omega) _ (Nat.le_trans (fits x i) (by omega))
  simp only [Option.some.injEq] at last
  exact ⟨_,by unfold budget; omega,pass start (pass body last)⟩

theorem index (i k : Nat) (g : Bool) (h : active x i g = true) (j : Index x)
    (e : word x i g = request x j) :
    Runs machine i (input x a b k) (decide (k = j.val)) (budget B) := by
  obtain ⟨l,u⟩ := SATLocate.bounds x i (marked x i (legal x i g h).1)
  rw [← SATRankIndex.index x i g h j e]
  exact call x a b i k (by omega)

theorem bound (n : Nat) : budget n ≤ 17000*(n+5)^8 := by
  have cap := SATRankGuard.bound n 0
  unfold SATRankGuard.budget at cap
  simp only [Nat.zero_add,Nat.one_mul] at cap
  have low : 5*(n+5) ≤ (n+5)^7 := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 7))
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have p : price n + (5*n+36) ≤ 17000*(n+5)^7 := by unfold price; omega
  have u := Nat.mul_le_mul (by omega : n+1 ≤ n+5) p
  have v := Nat.le_mul_of_pos_left (5*n+36) (Nat.succ_pos n)
  rw [Nat.mul_add,Nat.mul_left_comm (n+5) 17000,Nat.mul_comm (n+5) ((n+5)^7),
    ← Nat.pow_succ] at u
  rw [budget,Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left v _) u

end ATL.Complexity.SATRegisterEqual
