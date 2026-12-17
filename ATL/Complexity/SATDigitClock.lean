import ATL.Complexity.SATDigitVote

/-! Polynomial cost of local votes on well-sized input fields. -/
namespace ATL.Complexity.SATDigitClock
open SATDigitAddress SATDigitQuery SATRegisterClock

theorem shift (b l k : Nat) (hl : l+k ≤ 4*b+1) (hk : k ≤ b) :
    SATDigitOffset.cost l k ≤ 10*(b+5)^2 := by
  have t := Nat.mul_le_mul (by omega : k+1 ≤ b+5)
    (by omega : 2*k+9+(2*(l+k)+3) ≤ 10*(b+5))
  rw [Nat.mul_left_comm,← Nat.pow_two] at t
  exact t

theorem shifts (b m j : Nat) (hm : m ≤ b) (hj : j ≤ b) (ops : List Bool) (l : Nat)
    (hl : l + offset m j ops ≤ 4*b+1) :
    price m j l ops ≤ ops.length*(10*(b+5)^2) := by
  induction ops generalizing l with
  | nil => simp [price]
  | cons y ys ih =>
    let k := if y then m else j
    have e : offset m j (y :: ys) = k + offset m j ys := by simp [offset,k]
    rw [e,← Nat.add_assoc] at hl
    have t := shift b l k (by omega) (by unfold k; split <;> omega)
    rw [List.length_cons,Nat.succ_mul, Nat.add_comm (ys.length*_)]
    exact Nat.add_le_add t (ih (l+k) hl)

theorem query (b a m j : Nat) (ha : a ≤ b) (hm : m ≤ b) (hj : j < m)
    (cap : a*(m+m+1) ≤ 2*b) (ops : List Bool) (len : ops.length ≤ 2)
    (le : offset m j ops ≤ m+m) :
    cost (m+m) a m j ops ≤ 140*(b+5)^3 := by
  have p := SATProfileClock.build a (m+m) b ha (by omega) cap
  have t := Nat.le_trans (shifts b m j hm (by omega) ops (a*(m+m+1)+1) (by omega))
    (Nat.mul_le_mul_right _ len)
  have := grow b 3 (by decide)
  have := Nat.pow_le_pow_right (n := b+5) (by omega) (by decide : 2 ≤ 3)
  unfold cost clock SATProfileAddress.addr
  simp only [List.length_nil]
  omega

theorem bound (b a m j : Nat) (ha : a ≤ b) (hm : m ≤ b) (hj : j < m)
    (cap : a*(m+m+1) ≤ 2*b) :
    cost (m+m) a m j [true] ≤ 140*(b+5)^3 ∧
    cost (m+m) a m j [false] ≤ 140*(b+5)^3 ∧
    SATDigitVote.budget a m j ≤ 281*(b+5)^3 := by
  have h := query b a m j ha hm hj cap
  refine ⟨h [true] (by decide) (by simp [offset]),h [false] (by decide)
    (by simp [offset]; omega),?_⟩
  have := h [true,false] (by decide) (by simp [offset]; omega)
  have := h [true,true] (by decide) (by simp [offset])
  have := grow b 3 (by decide)
  unfold SATDigitVote.budget; omega

end ATL.Complexity.SATDigitClock
