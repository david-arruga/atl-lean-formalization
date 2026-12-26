import ATL.Complexity.ATSBatchWidth

/-! Indexed evaluation with the unchanged three-literal SAT adapter.
Every typed source has a fourth-power bound times a logarithmic
index width. With one membership per state on average, in particular
on every valid source, the logarithmic factor is absorbed as well. -/
namespace ATL.Complexity.ATSBatch
open Encoding ATSOracle ATSService

variable (x : Source)

theorem units_bound :
    x.menuEntries + 4*x.memberships + x.states.val*fixed x ≤
      x.states.val*(2*size x) := by
  have a := wire x
  have b := entries x
  have d := Nat.mul_le_mul_left x.memberships
    (show 2 ≤ 1 + indexWidth x.states.val by have := indexWidth_pos x.states.val; omega)
  have e : x.menuEntries + 4*x.memberships + fixed x ≤ 2*size x := by
    rw [fixed,Nat.mul_comm x.players.val]
    have := x.states.property
    omega
  have p := Nat.mul_le_mul_left x.states.val e
  have q := Nat.le_mul_of_pos_left (x.menuEntries + 4*x.memberships) x.states.property
  rw [Nat.mul_add x.states.val _ (fixed x)] at p
  omega

theorem allowance_bound : allowance x ≤ 2*size x*(x.states.val*rate x) := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (units_bound x))
  rw [Nat.mul_comm x.states.val,Nat.mul_assoc]
  exact Nat.le_refl _

theorem quadratic (h : Funded x) : allowance x ≤ 192*(size x)^2 := by
  apply Nat.le_trans (allowance_bound x)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (rate_bound x h))
  rw [Nat.pow_two,show 192 = 2*96 from rfl]
  exact Nat.le_of_eq (by ac_rfl)

variable (oracle : Oracle)

theorem invoice_log :
    invoice x (service oracle x) ≤ 2*(size x)^4*rate x := by
  have q : x.states.val ≤ size x := (Listed.Wire.fits x).states
  apply Nat.le_trans (invoice_bound x oracle)
  have e := Nat.le_trans (allowance_bound x)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (rate x) q))
  apply Nat.le_trans (Nat.mul_le_mul (batch_cap x) e)
  rw [Nat.pow_two,Nat.pow_succ,Nat.pow_succ,Nat.pow_two]
  exact Nat.le_of_eq (by ac_rfl)

/-- Uniform bound, including malformed rows and arbitrary replies. -/
theorem total_log :
    total x (service oracle x) ≤
      (96*indexWidth (2*size x+1)+280)*(size x+1)^4 := by
  have a := Nat.le_trans (invoice_log x oracle)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_left (Nat.le_succ (size x)) 4)))
  have b := work_cap x (view x (service oracle x))
  rw [Nat.mul_right_comm,rate,Nat.mul_add 2,← Nat.mul_assoc 2 48,show 2*48 = 96 from rfl,
    Nat.succ_eq_add_one,Nat.add_mul] at a
  rw [total,Nat.add_mul]
  omega

theorem invoice_quartic (h : Funded x) :
    invoice x (service oracle x) ≤ 192*(size x)^4 := by
  apply Nat.le_trans (invoice_bound x oracle)
  apply Nat.le_trans (Nat.mul_le_mul (batch_cap x) (quadratic x h))
  rw [Nat.mul_left_comm,← Nat.pow_add]
  exact Nat.le_refl _

theorem total_quartic (h : Funded x) :
    total x (service oracle x) ≤ 256*(size x+1)^4 := by
  have a := Nat.le_trans (invoice_quartic x oracle h)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ (size x)) 4))
  have b := work_cap x (view x (service oracle x))
  rw [Nat.succ_eq_add_one] at a
  rw [total]
  omega

theorem total_bound (ok : x.Valid) :
    total x (service oracle x) ≤ 256*(size x+1)^4 :=
  total_quartic x oracle (funded x ok)

end ATL.Complexity.ATSBatch
