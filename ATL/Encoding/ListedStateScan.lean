import ATL.Encoding.ListedStateProbe

namespace ATL.Encoding.Listed.StateDigits
variable {q : Nat}

def collect (xs : List (List (Fin q))) : List (Fin q) → (List (Fin q) × Nat) × Nat
  | [] => (([],1),0)
  | t :: ts =>
    let a := checkAll t xs
    let r := collect xs ts
    ((if a.1.1 then t :: r.1.1 else r.1.1,r.1.2+a.1.2+1),r.2+a.2)

theorem collect_eq (xs : List (List (Fin q))) (ts : List (Fin q)) :
    (collect xs ts).1 = scan xs ts := by
  induction ts <;> simp [collect,scan,check_eq, *]

theorem collect_bound (xs : List (List (Fin q))) (ts : List (Fin q)) :
    (collect xs ts).2 ≤ ts.length * mass xs * (3*indexWidth q) := by
  induction ts with
  | nil => simp [collect]
  | cons t ts ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_mul]
    exact Nat.add_le_add ih (check_bound t xs)

def intersection (xs : List (List (Fin q))) : (Option (Fin q) × Nat) × Nat :=
  let r := collect xs (List.finRange q)
  ((unique r.1.1,r.1.2),r.2)

theorem intersection_eq (xs : List (List (Fin q))) :
    (intersection xs).1 = resolve xs := by
  simp [intersection,collect_eq,resolve]

theorem intersection_iff (xs : List (List (Fin q))) (t : Fin q) :
    (intersection xs).1.1 = some t ↔ ∀ u, (∀ x ∈ xs, u ∈ x) ↔ u = t := by
  rw [intersection_eq,resolve_iff]

theorem intersection_bound (xs : List (List (Fin q))) :
    (intersection xs).2 ≤ q * mass xs * (3*indexWidth q) := by
  simpa only [intersection,List.length_finRange] using collect_bound xs (List.finRange q)

theorem charged (xs : List (List (Fin q))) :
    (intersection xs).2 ≤ (resolve xs).2 * (3*indexWidth q) := by
  apply Nat.le_trans (intersection_bound xs)
  rw [resolve_cost]
  apply Nat.mul_le_mul_right
  exact Nat.le_trans (Nat.mul_le_mul_left q (by omega)) (Nat.le_add_right ..)

end ATL.Encoding.Listed.StateDigits
