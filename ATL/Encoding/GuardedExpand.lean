import ATL.Encoding.GuardedEvaluation
import ATL.Encoding.GuardedBatch
import ATL.Encoding.ListedRequestWidths

/-! Materialize every successor in the repository's explicit table
order. A joint profile is built by a spine of k head/tail choices.
The tariff below includes an allowance of k+1 for each profile or
menu access, even if a direct indexed representation is unavailable. -/
namespace ATL.Encoding.Guarded.ToExplicit
open Listed.Wire.Pull.Schedule
variable {k p q : Nat}

theorem generate_out (d : Menus k) : (generate d).1.1 = fullProfiles d := by
  rw [generate_eq,ProfileCost.erase]
  rfl

theorem generate_le (d : Menus k) : (generate d).1.2 ≤ (k+1)*entries d := by
  rw [generate_eq,← GameBounds.product_eq]
  exact (ProfileCost.bound _ _ (fun a => (d a).property)
    (fun a => Nat.le_of_eq List.length_finRange)).2

/-- Each generated position pays for suffix traversal, map, append,
list length and its share of the head enumeration. Every suffix list
has at least one entry. Include also a fee for each recursion level. -/
def materialize (r : Row k p q) : Bill (List (Fin q)) :=
  let t := generate r.menus
  let v := table r.program t.1.1
  ⟨v.out,(k+1)*(12*t.1.2 + 5*t.2 + v.cost + 1)⟩

theorem materialize_out (r : Row k p q) :
    (materialize r).out = (fullProfiles r.menus).map r.program.run := by
  simp only [materialize,table_out,generate_out]

theorem output_length (r : Row k p q) :
    (materialize r).out.length = entries r.menus := by
  rw [materialize_out,List.length_map,fullProfiles_length]

def price (k g m : Nat) := (k+1)*(12*((k+1)*m) + 5*k + ((3*g+3)*m+1) + 1)

theorem materialize_le (r : Row k p q) :
    (materialize r).cost ≤ price k r.program.size (entries r.menus) := by
  have b := table_le r.program (generate r.menus).1.1
  rw [generate_out,fullProfiles_length] at b
  have a := generate_le r.menus
  have u : (generate r.menus).2 = k := by rw [generate_eq]
  unfold materialize price
  dsimp only
  apply Nat.mul_le_mul_left
  rw [generate_out]
  omega

theorem price_bound {g m b : Nat} (u : k ≤ b) (v : g ≤ b) (w : m ≤ 2^b) :
    price k g m ≤ 2^(3*b+6) := by
  have a : k+1 ≤ 2^b := Nat.le_trans (Nat.succ_le_succ u) Nat.lt_two_pow_self
  have z : g+1 ≤ 2^b := Nat.le_trans (Nat.succ_le_succ v) Nat.lt_two_pow_self
  have j := Nat.mul_le_mul a w
  have s := Nat.mul_le_mul z w
  rw [Nat.succ_mul] at s
  have h : 2^b ≤ 2^b * 2^b := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have e : 2^(3*b+6) = 2^b * (64 * (2^b * 2^b)) := by
    rw [show 3*b+6 = b+(6+(b+b)) by omega,Nat.pow_add,Nat.pow_add,Nat.pow_add]
  rw [e]
  apply Nat.mul_le_mul a
  rw [Nat.add_mul (3*g) 3 m, Nat.mul_assoc 3 g m]
  omega

/-- The measure counts the menus, including unused alternatives. -/
def mass (r : Row k p q) := k + Listed.choices r.menus + r.program.size

theorem exponential (r : Row k p q) : (materialize r).cost ≤ 2^(3*mass r+6) := by
  apply Nat.le_trans (materialize_le r)
  apply price_bound (by unfold mass; omega) (by unfold mass; omega)
  exact Nat.le_trans (Listed.entries_bound _) (Nat.pow_le_pow_right (by decide)
    (by unfold mass; omega))

end ATL.Encoding.Guarded.ToExplicit
