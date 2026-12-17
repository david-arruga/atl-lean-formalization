import ATL.Complexity.SATGuardRule

/-! Two fixed machines for arbitrary owner vectors, starting with
player argument zero. Every scan restores that argument. -/
namespace ATL.Complexity.SATGuardMachine
open SATGuardTape SATGuardLogic SATGuardLoop SATGuardRule SATProfileGuard

def positive := machine (combine (fun b t => !b || t) member (localTest SATDigitVote.positive)) yes
def grand := machine member yes
def sameMask := machine (combine (· == ·) member (localTest SATDigitVote.low)) yes
def outsider := machine (combine (· || ·) member (localTest SATDigitVote.negative)) member
def negative := combine (· || ·) grand (combine (· && ·) sameMask outsider)
def test (sign : Bool) := if sign then positive else negative

def digitCost (b : Nat) := 281*(b+5)^3
def perScan (b n : Nat) := clock n (price n+digitCost b) (price n)
def cost (b n : Nat) := 3*perScan b n

variable {n : Nat} (c : Vector Bool n) (ds : List Nat) (m j b : Nat)
local notation "v" => votes n m ds
local notation "S" => state c ds m j
local notation "Budget" => digitCost b
local notation "P" => price n

theorem always : Visits c ds m j yes (fun _ => true) P :=
  fun _ => ⟨0,Nat.zero_le _,DecisionSeq.stopped ..⟩

theorem members : Visits c ds m j member (inside c) P := owns c ds m j

theorem grand_call : Runs grand (S 0) (all (inside c)) (perScan b n) := by
  have h := SATGuardLoop.call c ds m j (members c ds m j) (always c ds m j)
  apply raise h
  unfold perScan clock charge
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.le_refl _)

variable (len : ds.length = n) (ok : ∀ u ∈ ds, u ≤ m+m) (lt : j < m)
  (hm : m ≤ b) (hn : n ≤ b) (cap : n*(m+m+1) ≤ 2*b)
include len ok lt hm hn cap

theorem local_calls (a : Fin n) :
    Runs (localTest SATDigitVote.low) (S a.val) (v a).isLeft Budget ∧
    Runs (localTest SATDigitVote.positive) (S a.val) (decide (v a = .inl j)) Budget ∧
    Runs (localTest SATDigitVote.negative) (S a.val) (decide (v a = .inr j)) Budget := by
  have e := List.getElem?_eq_getElem (by omega : a.val < ds.length)
  obtain ⟨h₁,h₂,h₃⟩ := SATDigitClock.bound b a.val m j (by omega) hm lt
    (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : a.val ≤ n)) cap)
  simp only [votes,e,Option.getD_some]
  unfold digitCost
  exact ⟨raise (data c ds m j (SATDigitVote.sign_call ds _ m j _ ok e)) (by omega),
    raise (data c ds m j (SATDigitVote.positive_call ds _ m j _ ok e lt)) (by omega),
    raise (data c ds m j (SATDigitVote.negative_call ds _ m j _ ok e lt)) h₃⟩

theorem positive_call :
    Runs positive (S 0) (decide (SATVoteGuard.positive c v j)) (perScan b n) := by
  have eq : decide (SATVoteGuard.positive c v j) = all (pos c v j) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,positive_iff]
  rw [eq]
  exact SATGuardLoop.call c ds m j
    (M := combine (fun b t => !b || t) member (localTest SATDigitVote.positive))
    (f := pos c v j) (C := P+Budget)
    (fun a => both _ (owns c ds m j a) (local_calls c ds m j b len ok lt hm hn cap a).2.1)
    (always c ds m j)

theorem negative_call :
    Runs negative (S 0) (decide (SATVoteGuard.negative c v j)) (cost b n) := by
  have h := local_calls c ds m j b len ok lt hm hn cap
  have u : Runs sameMask (S 0) (all (agrees c v)) (perScan b n) :=
    SATGuardLoop.call c ds m j
      (M := combine (· == ·) member (localTest SATDigitVote.low))
      (f := agrees c v) (C := P+Budget) (fun a => both _ (owns c ds m j a) (h a).1)
      (always c ds m j)
  have z : Runs outsider (S 0) (check (neg c v j) (inside c) (List.finRange n)) (perScan b n) :=
    SATGuardLoop.call c ds m j
      (M := combine (· || ·) member (localTest SATDigitVote.negative))
      (f := neg c v j) (C := P+Budget) (fun a => both _ (owns c ds m j a) (h a).2.2)
      (members c ds m j)
  have eq := Bool.eq_iff_iff.mpr ((negative_iff c v j).trans (show SATVoteGuard.negative c v j ↔ decide (SATVoteGuard.negative c v j) = true by rw [decide_eq_true_eq]))
  rw [← eq,cost,show 3*perScan b n = perScan b n+(perScan b n+perScan b n) by omega]
  exact both (· || ·) (grand_call c ds m j b) (both (· && ·) u z)

end ATL.Complexity.SATGuardMachine
