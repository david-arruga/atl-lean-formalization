import ATL.Encoding.RelationGatherDrain

/-! Quadratic in framed profile and unary destination bits together.
Both rewinds count even for a rejected reply. -/
namespace ATL.Encoding.Listed.Relation.VM.Gather
open Forward Group Wire.Pull.Path ActionBits

theorem fields (x : Spine) : x.length ≤ (pack x).length := by
  induction x with
  | nil => exact Nat.zero_le _
  | cons i x ih => rw [pack,putHeader_length,List.length_cons]; omega

theorem entries_le (rs : List Line) : rs.length ≤ weight rs := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    obtain ⟨z,n⟩ := r
    rw [weight_cons,List.length_cons]
    omega

variable (m : Word) (x : Spine) (ts rs : List Line)

theorem rows_le (hx : x.length = m.length) (ok : fits m rs) :
    rowsTime m x rs ≤ (2*(pack x).length+m.length+4)*rs.length + weight rs := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    obtain ⟨z,n⟩ := r
    have e := cost x z (hx.trans (ok (z,n) (by simp)).symm)
    have h := ih (fun r t => ok r (by simp [t]))
    rw [weight_cons,List.length_cons,Nat.mul_succ]
    change lineTime m x (z,n) + rowsTime m x rs ≤ _
    simp only [lineTime,testTime]
    omega

theorem step_le (hx : x.length = m.length) (ok : fits m rs) :
    stepTime m x rs ≤ (10*(pack x).length+10)*(weight rs+1) := by
  have g : callTime m x rs ≤ innerTime m x rs := by unfold callTime; split <;> omega
  have b := fields x
  have e := Nat.le_trans (rows_le m x rs hx ok) (Nat.add_le_add_right
    (Nat.mul_le_mul (show 2*(pack x).length+m.length+4 ≤ 10*(pack x).length+8 by omega)
      (entries_le rs)) (weight rs))
  rw [stepTime,keyTime,Nat.mul_succ,Nat.add_mul]
  rw [Nat.add_mul] at e
  have u : (actions rs).length + (destinations rs).length = weight rs := rfl
  unfold innerTime at g
  omega

theorem total_le (ht : fits m ts) (ok : fits m rs) :
    total m ts rs ≤ 5*weight ts*(weight rs+1) := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons r ts ih =>
    obtain ⟨z,n⟩ := r
    have a := step_le m z rs (ht (z,n) (by simp)) ok
    have b := ih (fun r t => ht r (by simp [t]))
    change stepTime m z rs + total m ts rs ≤ _
    rw [weight_cons,Nat.mul_add 5,Nat.add_mul]
    exact Nat.add_le_add (Nat.le_trans a (Nat.mul_le_mul_right _ (by omega))) b

def budget (N : Nat) := (5*N+3)*(N+1)

theorem bound (ok : fits m rs) (N : Nat) (h : weight rs ≤ N) : time m rs ≤ budget N := by
  have a := Nat.le_trans (total_le m rs rs ok ok)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 5 h) (Nat.add_le_add_right h 1))
  have b := entries_le rs
  rw [time,drainTime,budget,Nat.add_mul]
  omega

def start (m : Word) (rs : List Line) (d o : Word) := outer m rs rs d o

theorem physical (d o : Word) (ok : fits m rs) :
    let a := Local.install (start m rs d o)
    Local.after prog (2*time m rs) a =
      Local.install (finish m d (push (encoded (groups m rs)) o)) ∧
    ∀ j, Local.stopped prog (Local.after prog j a).phase = true ↔ 2*time m rs ≤ j :=
  Local.physical prog (first m d o rs ok)

end ATL.Encoding.Listed.Relation.VM.Gather
