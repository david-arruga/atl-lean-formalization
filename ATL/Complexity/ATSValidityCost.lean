import ATL.Complexity.ATSValidityPair
import ATL.Complexity.ATSOracleCost

/-! MC-011. The pair scan repeats row work quadratically in the
state count. Summing the raw memberships and menu lengths over
all rows first keeps the global upper bound cubic, even if a row
has empty proposals and the singleton law fails. -/
namespace ATL.Complexity.ATSValidity
open Encoding Encoding.Guarded Encoding.Listed.Certificate

private theorem combine {d : Nat} (f g : Fin d → Nat) :
    sum (fun i => f i + g i) = sum f + sum g := by
  unfold sum
  induction List.finRange d with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,List.sum_cons]; omega

variable {k p q : Nat} (t u : Fin q) (r : Listed.Row k p q)

theorem shared_cost :
    (shared t u r).cost ≤ 6*(r.weight + Listed.choices r.menus) + 9*k+3 := by
  have b := sum_affine (fun a => (localPair t u r a).cost)
    (fun a => Listed.mass (r.moves a)+(r.menus a).val) 6 2 (by
      intro a
      have l := both_cost t u (r.moves a)
      simp only [localPair,Listed.Row.menus]
      omega)
  rw [combine] at b
  rw [shared,every_cost]
  change sum _ ≤ 6*(r.weight+Listed.choices r.menus)+2*k at b
  omega

theorem exclude_cost :
    (exclude t u r).cost ≤ 6*(r.weight + Listed.choices r.menus) + 9*k+6 := by
  have b := shared_cost t u r
  rw [exclude]
  split <;> dsimp only <;> omega

theorem unique_cost (pos : 0 < q) :
    (unique r).cost ≤ (6*(r.weight + Listed.choices r.menus) + 9*k+26) * q^2 := by
  let A := 6*(r.weight + Listed.choices r.menus) + 9*k+6
  have c (t : Fin q) :
      (every fun u => exclude t u r).cost ≤ A*q+7*q+3 := by
    rw [every_cost]
    have h := sum_constant (fun u => (exclude t u r).cost) A (fun u => exclude_cost t u r)
    omega
  have d := sum_constant (fun t => (every fun u => exclude t u r).cost) _ c
  rw [unique,every_cost]
  have z : q ≤ q*q := Nat.le_trans (Nat.le_refl q) (Nat.le_mul_of_pos_right _ pos)
  change _ ≤ (A+20)*q^2
  rw [Nat.pow_two,Nat.add_mul,← Nat.mul_assoc A]
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 7] at d
  omega

variable (x : Listed.Source)

/-- Every row is read once before the local pair scan. -/
def distinct := every (fun s : Fin x.states.val =>
  let b := unique (x.rows s)
  (⟨b.out,b.cost+1⟩ : Bill Bool))

theorem distinct_iff :
    (distinct x).out = true ↔ ∀ s, Unambiguous (x.rows s) := by
  simp only [distinct,every_spec,unique_iff]

theorem distinct_charge :
    (distinct x).cost ≤
      (6*(x.memberships+x.menuEntries)+(9*x.players.val+26)*x.states.val)*x.states.val^2
        + 8*x.states.val + 3 := by
  let q := x.states.val
  let k := x.players.val
  let g (s : Fin q) := (x.rows s).weight + Listed.choices (x.rows s).menus
  have h := sum_affine (fun s => (unique (x.rows s)).cost+1) g (6*q^2) ((9*k+26)*q^2+1)
    (fun s => by
      have u := unique_cost (x.rows s) x.states.property
      rw [Nat.add_assoc (6*_),Nat.add_mul (6*_) (9*x.players.val+26),
        Nat.mul_right_comm 6] at u
      exact Nat.add_le_add_right u _)
  have gs : sum g = x.memberships + x.menuEntries :=
    combine (fun s => (x.rows s).weight) (fun s => Listed.choices (x.rows s).menus)
  rw [gs,Nat.add_mul ((9*k+26)*q^2) 1,Nat.one_mul] at h
  simp only [distinct,every_cost]
  apply Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h _) _)
  unfold q k
  rw [Nat.mul_right_comm 6,Nat.mul_right_comm (9*x.players.val+26),
    Nat.add_mul (6*_) ((9*x.players.val+26)*x.states.val)]
  omega

end ATL.Complexity.ATSValidity
