import ATL.Encoding.ListedCertCorrect
import ATL.Encoding.ListedSetSize

/-! MC-011. Work on a typed valid ATS with indexed player and
target masks and a word per witness coordinate. The price includes
the legality test. The answer does not rely on an exponential
validation or an expansion of the input into complete profiles. -/
namespace ATL.Encoding.Listed.Certificate
open Guarded
variable {k p q : Nat} (r : Row k p q) (c : Fin k → Bool) (u : Fin q → Bool) (w : Fin k → Nat)

theorem legal_cost :
    (good r w).cost ≤ 2*choices r.menus + 11*k+3 := by
  have b := sum_affine (fun a => (legal r w a).cost) (fun a => (r.menus a).val) 2 4 (by
    intro a
    simp only [legal,FromATS.count_spec,Row.menus]
    omega)
  rw [good,every_cost]
  change sum _ ≤ 2*choices r.menus+4*k at b
  omega

private theorem combine (f g : Fin k → Nat) :
    sum (fun i => f i + g i) = sum f + sum g := by
  unfold sum
  induction List.finRange k with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.sum_cons]; omega

theorem next_cost (t : Fin q) :
    (possibleNext r c w t).cost ≤ 3*(r.weight + choices r.menus) + 12*k+3 := by
  have b := sum_affine (fun a => (probe r c w t a).cost)
    (fun a => Listed.mass (r.moves a)+(r.menus a).val) 3 5 (by
      intro a
      have l := test_linear (c a) (r.moves a) (w a) t
      simp only [probe,Row.menus]
      omega)
  rw [combine] at b
  rw [possibleNext,every_cost]
  change sum _ ≤ 3*(r.weight+choices r.menus)+5*k at b
  omega

theorem cost (ok : r.Valid) :
    (verify r c u w).cost ≤ (18*r.weight+13)*q+13*r.weight+7 := by
  have a := FromATS.players_le r
  have b := r.choices_le ok
  have l := legal_cost r w
  have h := sum_constant (fun t => (safe r c u w t).cost) (18*r.weight+6) (by
    intro t
    have := next_cost r c w t
    simp only [safe]
    omega)
  simp only [verify,every_cost,Nat.add_mul] at h ⊢
  omega

theorem coordinate (ok : r.Valid) (h : (verify r c u w).out = true) (a : Fin k) :
    w a < r.weight := by
  have l := ((accepted r c u w).mp h).1 a
  have b : (r.menus a).val ≤ choices r.menus := local_le (fun i => (r.menus i).val) a
  exact Nat.lt_of_lt_of_le l (Nat.le_trans b (r.choices_le ok))

variable (x : Source) (ok : x.Valid) (s : Fin x.states.val)
    (mask : Fin x.players.val → Bool) (goal : Fin x.states.val → Bool)

include ok in
theorem budget (v : Fin x.players.val → Nat) :
    (verify (x.rows s) mask goal v).cost ≤ 32*(x.memberships+1)*(x.states.val+1) := by
  have t := cost (x.rows s) mask goal v (ok s)
  have l := x.local_weight s
  have b := Nat.mul_le_mul_right x.states.val l
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at t ⊢
  omega

theorem bounded :
    (x.system ok).toModel.cpre (fun a => mask a = true) (fun t => goal t = true) s ↔
      ∃ v : Fin x.players.val → Fin x.memberships,
        (verify (x.rows s) mask goal (fun a => (v a).val)).out = true := by
  rw [← correct]
  constructor
  · rintro ⟨v,h⟩
    exact ⟨fun a => ⟨v a,Nat.lt_of_lt_of_le (coordinate _ _ _ _ (ok s) h a)
      (x.local_weight s)⟩,h⟩
  · rintro ⟨v,h⟩
    exact ⟨_,h⟩

end ATL.Encoding.Listed.Certificate
