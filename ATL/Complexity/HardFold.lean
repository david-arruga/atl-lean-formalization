import ATL.Complexity.HardFragment

/-! Binary payload bounds for the expanded Boolean folds. The terminal
tautology and the negations in each disjunct are charged even for empty lists. -/
namespace ATL.Complexity.HardFold
open HardLogic HardNames HardField HardTriple HardRules ClaimGame
variable {p n a : Nat} (b r : Nat)
local notation "B" => (b+20)
local notation "Q" => (r*B)
local notation "U" => (r*Q)

variable {α : Type} (z : Fin p) (xs : List α) (f : α → F p)

theorem conjunction (k : Nat) (h : ∀ x ∈ xs, (f x).payloadBits b ≤ k) :
    (every z xs f).payloadBits b ≤ xs.length * (k+12) + 2*b + 12 := by
  induction xs with
  | nil => simp [every,top,CTL.Formula.payloadBits]; omega
  | cons x xs ih =>
    have := ih (fun y hy => h y (by simp [hy]))
    have := h x (by simp)
    change (both (f x) (every z xs f)).payloadBits b ≤ _
    simp only [both,CTL.Formula.payloadBits,List.length_cons,Nat.succ_mul]
    omega

theorem disjunction (k : Nat) (h : ∀ x ∈ xs, (f x).payloadBits b ≤ k) :
    (anyOf z xs f).payloadBits b ≤ xs.length * (k+15) + 2*b + 15 := by
  have := conjunction b z xs (fun x => .neg (f x)) (k+3) (by
    intro x hx
    simp only [CTL.Formula.payloadBits]
    have := h x hx
    omega)
  simp only [anyOf,CTL.Formula.payloadBits]
  rw [show k+15 = k+3+12 by omega]
  omega

theorem scale (l c v : Nat) (hl : l ≤ r) (hr : 1 ≤ r) (hv : B ≤ v) :
    l * (c*v+15) + 2*b + 15 ≤ (c+3)*(r*v) := by
  have mul := Nat.mul_le_mul hl (show c*v+15 ≤ (c+1)*v by rw [Nat.succ_mul]; omega)
  rw [Nat.mul_left_comm, Nat.succ_mul] at mul
  have := Nat.mul_le_mul_right v hr
  rw [Nat.one_mul] at this
  rw [Nat.add_mul]
  omega

theorem all_bound (c v : Nat) (hl : xs.length ≤ r) (hr : 1 ≤ r) (hv : B ≤ v)
    (h : ∀ x ∈ xs, (f x).payloadBits b ≤ c*v) :
    (every z xs f).payloadBits b ≤ (c+3)*(r*v) := by
  have := conjunction b z xs f _ h
  have := Nat.mul_le_mul_left xs.length (show c*v+12 ≤ c*v+15 by omega)
  have := scale b r xs.length c v hl hr hv
  omega

theorem any_bound (c v : Nat) (hl : xs.length ≤ r) (hr : 1 ≤ r) (hv : B ≤ v)
    (h : ∀ x ∈ xs, (f x).payloadBits b ≤ c*v) :
    (anyOf z xs f).payloadBits b ≤ (c+3)*(r*v) :=
  Nat.le_trans (disjunction b z xs f _ h) (scale b r xs.length c v hl hr hv)

end ATL.Complexity.HardFold
