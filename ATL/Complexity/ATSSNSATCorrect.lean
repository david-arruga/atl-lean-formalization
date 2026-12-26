import ATL.Complexity.ATSSNSATUntil
import ATL.Complexity.ATSSNSATAnswers

/-! LMO08, Lemma 3.11, with zero-based levels. A challenge of a
positive answer descends one level at the same formula depth.
A negative challenge descends and reduces the formula depth.
Induction on the level therefore treats both possibilities. -/
namespace ATL.Complexity.ATSSNSAT
variable {m n p : Nat} (x : Instance m n p)

theorem calibrated (z : Fin p → Bool) (hz : Solves x z)
    (r : Fin p) (t : Nat) (lt : r.val < t) :
    Win x t (.root r) ↔ z r = true := by
  have claim (d : Nat) : ∀ i : Fin p, i.val < d →
      ∀ k : Nat, i.val < k → (Win x k (.root i) ↔ z i = true) := by
    induction d with
    | zero => intro i hi; omega
    | succ d ih =>
      intro i hi k hk
      cases k with
      | zero => omega
      | succ k =>
        rw [root_iff,hz i,honest_iff]
        apply exists_congr
        intro v
        apply and_congr_right
        intro _
        unfold Honest
        apply forall_congr'
        intro u
        apply forall_congr'
        intro hu
        have small : u.val < d := by omega
        cases e : v (.inr u) with
        | true =>
          rw [sign,if_pos rfl,ih u small (k+1) (by omega)]
          exact eq_comm
        | false =>
          rw [sign,if_neg Bool.false_ne_true,negative_iff,ih u small k (by omega)]
          cases z u <;> simp
  exact claim p r r.isLt t lt

theorem correct (r : Fin p) (t : Nat) (lt : r.val < t) :
    (system x).toModel.Satisfies (psi m p t) (.root r) ↔ answer x r = true :=
  calibrated x (answer x) (solves x) r t lt

theorem all_levels (r : Fin p) :
    (system x).toModel.Satisfies (psi m p p) (.root r) ↔ answer x r = true :=
  correct x r p r.isLt

def Yes (h : 0 < p) := answer x ⟨p-1,by omega⟩ = true

theorem last (h : 0 < p) :
    (system x).toModel.Satisfies (psi m p p) (.root ⟨p-1,by omega⟩) ↔ Yes x h :=
  all_levels x _

end ATL.Complexity.ATSSNSAT
