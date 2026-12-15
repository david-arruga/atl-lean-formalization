import ATL.Complexity.StrideBack

/-! One table bit advances the clock. The same exact time formula
holds on wraparound and on a continuing unary count. -/
namespace ATL.Complexity.StrideStep
open FieldDirectory DecisionLink FieldCell TickPath StrideTape StrideControl

variable (d : FieldDirectory.Row) (s : Tape 21) (p : Int) (u : Nat)
def time := 2*((finish d : Int)-p).toNat+2*u+4
theorem reindex {x y : Config 10 864} {m n : Nat} (h : Path machine x m y) (e : m = n) : Path machine x n y := e ▸ h

theorem call (lt : p < finish d) (le : u < d.width)
    (next : tag d (p+1) = if p+1 = finish d then .last
      else if u+1 = d.width then .more else .plain) :
    Call machine p (state d s p u false) (time d p u) (decide (p+1 ≠ finish d))
      (p+1) (state d s (p+1) (if u+1 = d.width then 0 else u+1) false) := by
  have a := reach d s p u lt
  have b := StrideBack.stamp d s p (if u+1 = d.width then 0 else u+1)
    (decide (u+1 = d.width)) (by simpa only [decide_eq_true_eq] using next)
  refine ⟨if p+1 = finish d then 9 else 8,?_,?_⟩
  · by_cases h : u+1 = d.width
    · rw [if_pos h,decide_eq_true h] at b
      rw [if_pos h]
      have g := join (join (join a (StrideClock.wrap d s p u lt h))
        (StrideBack.returnTo d s p 0 true lt ((finish d : Int)-1) (by omega))) b
      apply reindex g
      unfold time
      omega
    · rw [if_neg h,decide_eq_false h] at b
      rw [if_neg h]
      have g := join (join (join a (StrideClock.grow d s p u lt (by omega)))
        (StrideBack.returnTo d s p (u+1) false lt (tip d u-1) (by unfold tip; omega))) b
      apply reindex g
      unfold time tip
      omega
  · by_cases h : p+1 = finish d
    · rw [if_pos h,decide_eq_false (by exact fun g => g h)]; rfl
    · rw [if_neg h,decide_eq_true h]; rfl

theorem cap (lo : d.start ≤ p) (le : u < d.width) :
    time d p u ≤ 4*finish d+4 := by
  have h : d.width ≤ finish d := by
    have e := Nat.mul_le_mul_right d.width d.nonempty
    rw [Nat.one_mul] at e
    unfold finish addr
    omega
  unfold time; omega

end ATL.Complexity.StrideStep
