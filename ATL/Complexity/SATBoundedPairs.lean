import ATL.Complexity.SATSlotCount

/-! A controller for every positive slot count up to a fixed ceiling.
Only the matching matrix is executed. A negative structural test means
the reduction is unavailable, which is distinct from unsatisfiability. -/
namespace ATL.Complexity.SATBoundedPairs
open Encoding SATSlotLogic SATChildView SATCommonVotes SATLive SATLiveChecks
open DecisionSeq TypeElimination.Voting

def branch (k : Nat) : Test :=
  ⟨_,follow (SATSlotCount.machine k).2 (SATCommonNext.machine (k+1)).2⟩
def select : Nat → Test
  | 0 => ⟨_,stop SATChildView.width false⟩
  | k+1 => combine (· || ·) (branch k) (select k)
def machine (limit : Nat) : Test := ⟨_,follow SATCommonCheck.machine.2 (select limit).2⟩

def cost : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => SATSlotCount.clock n k + SATCommonNext.cost (k+1) n + cost k n
def clock (limit n : Nat) := SATCommonCheck.clock n+cost limit n

variable (x : FormulaInput) (pos : 0 < x.players) (v : Word) (reach : SATBankLoop.Reachable x v)
  (d w : Word) (i : Fin (rows x v).length) (cur : Current x v d w i)
local notation "B" => List.length (encodeFormula x)
local notation "m" => List.length (slots x.tree)
local notation "s" => SATChildView.clean (SATBankTape.atRow x w v d)
local notation "ans" => SATLiveChecks.next x v i
include pos reach cur

theorem single (h : Common x) (k : Nat) :
    Runs (branch k) (-3) s (decide (m = k+1) && ans)
      (SATSlotCount.clock B k + SATCommonNext.cost (k+1) B) := by
  obtain ⟨_,ht,p⟩ := SATSlotCount.row x k w v d
  by_cases e : m = k+1
  · rw [decide_eq_true e] at p ⊢
    obtain ⟨_,hu,q⟩ := SATCommonNext.call (k+1) x pos e h v reach d w i cur
    exact ⟨_,Nat.add_le_add ht hu,pass p q⟩
  · rw [decide_eq_false e] at p ⊢
    exact ⟨_,Nat.le_trans ht (Nat.le_add_right ..),fail _ p⟩

theorem choose (h : Common x) (limit : Nat) :
    Runs (select limit) (-3) s (decide (m ≤ limit) && ans) (cost limit B) := by
  induction limit with
  | zero =>
    rw [decide_eq_false (Nat.not_le.mpr h.nonzero)]
    exact ⟨0,Nat.le_refl _,stopped ..⟩
  | succ k ih =>
    have p := (single x pos v reach d w i cur h k).combine (· || ·) ih
    have e : ((decide (m = k+1) && ans) || (decide (m ≤ k) && ans)) =
        (decide (m ≤ k+1) && ans) := by
      apply Bool.eq_iff_iff.mpr
      cases SATLiveChecks.next x v i <;> simp <;> omega
    rw [e] at p
    exact p

theorem call (limit : Nat) :
    Runs (machine limit) (-3) s (SATCommonCheck.result x && (decide (m ≤ limit) && ans))
      (clock limit B) := by
  obtain ⟨_,ht,p⟩ := SATCommonCheck.row x w v d
  cases e : SATCommonCheck.result x <;> rw [e] at p
  · exact ⟨_,Nat.le_trans ht (Nat.le_add_right ..),fail _ p⟩
  · obtain ⟨_,hu,q⟩ := choose x pos v reach d w i cur ((SATCommonCheck.spec x).mp e) limit
    exact ⟨_,Nat.add_le_add ht hu,pass p q⟩

omit cur reach in
theorem nextTest (limit : Nat) (h : Common x) (le : m ≤ limit)
    (r : SATBankLoop.Reachable x v) :
    SATPairChecks.NextTest (machine limit).2 x v (clock limit B) := by
  intro u p j c
  have t := call x pos v r u p j c limit
  rw [(SATCommonCheck.spec x).mpr h,decide_eq_true le,Bool.true_and,Bool.true_and] at t
  exact t

end ATL.Complexity.SATBoundedPairs
