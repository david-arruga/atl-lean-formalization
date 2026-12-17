import ATL.Complexity.SATInput
import ATL.Satisfiability.MatchingCost

/-! Count candidate/profile tests along pruning, including the final
stationary round. This measure excludes the internal work of a test. -/
namespace ATL.Complexity.SATMatching
open Encoding TypeElimination TypeElimination.Voting
variable {k p : Nat} (f : InputFormula k p)

abbrev Rows (k p : Nat) := List (List (InputFormula k p))

def requests (rows : Rows k p) :=
  rows.flatten.eraseDups.filterMap Eventuality.ofFormula

def roundCost (rows : Rows k p) : Nat :=
  ((requests rows).map fun e => (MatchingCost.table f e rows rows.length).2).sum +
  (rows.map fun r => (MatchingCost.next f rows r).2).sum

def cost : Nat → Rows k p → Nat
  | 0, _ => 0
  | n+1, rows =>
    let next := prune f rows
    roundCost f rows + if next = rows then 0 else cost n next

theorem requests_le {rows : Rows k p} (sub : rows.Sublist (types f)) :
    (requests rows).length ≤ 4 * f.decode.nodeCount := by
  apply Nat.le_trans (List.length_filterMap_le ..)
  apply Nat.le_trans _ (closure_size f).2
  apply (eraseDups_spec rows.flatten).1.length_le_of_subset
  intro x hx
  obtain ⟨r, hr, h⟩ := List.mem_flatten.mp (List.mem_eraseDups.mp hx)
  exact (isType_of_mem (sub.subset hr)).subset x h

theorem profiles : (2 * (slots f).length + 1)^k ≤ 2^(2 * (slots f).length * k) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self) _

private theorem sum_le {α : Type} (xs : List α) (g : α → Nat) {a b : Nat}
    (len : xs.length ≤ 2^a) (each : ∀ x, g x ≤ 2^b) :
    (xs.map g).sum ≤ 2^(a+b) := by
  rw [Nat.pow_add]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ len)
  clear len
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm]
    exact Nat.add_le_add ih (each x)

theorem round_le {rows : Rows k p} (sub : rows.Sublist (types f)) :
    roundCost f rows ≤ 2^(16 * f.decode.nodeCount + 2 * (slots f).length * k + 1) := by
  let l := 4 * f.decode.nodeCount
  let u := 2 * (slots f).length * k
  have r : rows.length ≤ 2^l := Nat.le_trans sub.length_le (types_length_le f)
  have t : ∀ e, (MatchingCost.table f e rows rows.length).2 ≤ 2^(l+(l+(u+l))) := by
    intro e
    apply Nat.le_trans (MatchingCost.table_spec ..).2
    simp only [Nat.pow_add]
    have d := Nat.le_trans (Eventuality.directions_length_le f e)
      (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ _) k) (profiles f))
    exact Nat.mul_le_mul r (Nat.mul_le_mul r (Nat.mul_le_mul d r))
  have s : ∀ x, (MatchingCost.next f rows x).2 ≤ 2^(u+l) := by
    intro x
    apply Nat.le_trans (MatchingCost.next_spec ..).2
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (profiles f) (by split <;> omega)
  have q : (requests rows).length ≤ 2^l :=
    Nat.le_trans (requests_le f sub) (Nat.le_of_lt Nat.lt_two_pow_self)
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.add_le_add
    (Nat.le_trans (sum_le _ _ q t) (Nat.pow_le_pow_right (by decide) (by unfold l u; omega)))
    (Nat.le_trans (sum_le _ _ r s) (Nat.pow_le_pow_right (by decide) (by unfold l u; omega)))

theorem cost_le (n : Nat) {rows : Rows k p} (sub : rows.Sublist (types f)) :
    cost f n rows ≤ n * 2^(16 * f.decode.nodeCount + 2 * (slots f).length * k + 1) := by
  induction n generalizing rows with
  | zero => simp [cost]
  | succ n ih =>
    rw [cost, Nat.succ_mul, Nat.add_comm (n * _)]
    apply Nat.add_le_add (round_le f sub)
    split
    · exact Nat.zero_le _
    · exact ih ((prune_sublist f rows).trans sub)

theorem encoded {w : Word} {x : FormulaInput} (ok : SATInput.parse w = some x) :
    cost x.tree (types x.tree).length (types x.tree) ≤ 2^(7 * w.length) := by
  apply Nat.le_trans (cost_le x.tree _ (List.Sublist.refl _))
  apply Nat.le_trans (Nat.mul_le_mul_right _ (types_length_le x.tree))
  rw [← Nat.pow_add, Nat.mul_assoc 2 _ x.players, Nat.mul_comm _ x.players]
  have := SATInput.size ok
  exact Nat.pow_le_pow_right (by decide) (by omega)

end ATL.Complexity.SATMatching
