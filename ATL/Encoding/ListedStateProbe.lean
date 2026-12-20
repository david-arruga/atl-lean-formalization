import ATL.Encoding.ListedStateDigits

namespace ATL.Encoding.Listed.StateDigits
variable {q : Nat}

/-- The inner pair retains the list receipt. A suffix hit suppresses the
comparison at the current cell, while the cell itself is still visited. -/
def search (t : Fin q) : List (Fin q) → (Bool × Nat) × Nat
  | [] => ((false,1),0)
  | u :: us =>
    let r := search t us
    if r.1.1 then ((true,r.1.2+1),r.2)
    else
      let c := compareState u t
      ((c.1,r.1.2+1),r.2+c.2)

theorem search_eq (t : Fin q) (xs : List (Fin q)) :
    (search t xs).1 = probe t xs := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    simp only [search,probe,ih]
    cases (probe t us).1 <;> simp [faithful]

theorem skip (t u : Fin q) {us : List (Fin q)} (h : t ∈ us) :
    (search t (u :: us)).2 = (search t us).2 := by
  simp only [search,search_eq,(probe_spec t us).mpr h,if_true]

theorem duplicates (t : Fin q) (xs : List (Fin q)) :
    (search t (xs ++ [t])).2 = 3*indexWidth q := by
  induction xs with
  | nil => simp [search,match_cost]
  | cons u us ih => rw [List.cons_append,skip t u (by simp),ih]

theorem search_bound (t : Fin q) (xs : List (Fin q)) :
    (search t xs).2 ≤ xs.length * (3*indexWidth q) := by
  induction xs with
  | nil => simp [search]
  | cons u us ih =>
    rw [List.length_cons,Nat.succ_mul,search]
    split
    · exact Nat.le_trans ih (Nat.le_add_right ..)
    · exact Nat.add_le_add ih (cost u t)

/-- Every proposal reports inspections even if another proposal failed. -/
def checkAll (t : Fin q) : List (List (Fin q)) → (Bool × Nat) × Nat
  | [] => ((true,1),0)
  | x :: xs =>
    let r := checkAll t xs
    let a := search t x
    ((r.1.1 && a.1.1,r.1.2+a.1.2+1),r.2+a.2)

theorem check_eq (t : Fin q) (xs : List (List (Fin q))) :
    (checkAll t xs).1 = test t xs := by
  induction xs <;> simp [checkAll,test,search_eq, *]

theorem check_bound (t : Fin q) (xs : List (List (Fin q))) :
    (checkAll t xs).2 ≤ mass xs * (3*indexWidth q) := by
  induction xs with
  | nil => simp [checkAll]
  | cons x xs ih =>
    have e : mass (x :: xs) = mass xs + x.length := by simp [mass,Nat.add_comm]
    rw [e,Nat.add_mul]
    exact Nat.add_le_add ih (search_bound t x)

end ATL.Encoding.Listed.StateDigits
