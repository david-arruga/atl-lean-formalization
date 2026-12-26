import ATL.Encoding.GuardedChoicesGame

/-! Local certificate test for a listed ATS. The coalition fixes one
position for each of its players. Other players may use any proposal
containing the candidate state. Both scans stop at the first witness. -/
namespace ATL.Encoding.Listed.Certificate
open Guarded
variable {q : Nat}

/-- A list inspection, comparison and branch per visited destination. -/
def contains (t : Fin q) : List (Fin q) → Bill Bool
  | [] => ⟨false,1⟩
  | u :: us =>
    if u = t then ⟨true,3⟩
    else
      let tail := contains t us
      ⟨tail.out,tail.cost+3⟩

theorem contains_spec (t : Fin q) (ys : List (Fin q)) :
    (contains t ys).out = true ↔ t ∈ ys := by
  induction ys with
  | nil => simp [contains]
  | cons u us ih =>
    by_cases h : u = t
    · simp [contains,h]
    · simp [contains,h,Ne.symm h,ih]

theorem contains_cost (t : Fin q) (ys : List (Fin q)) :
    (contains t ys).cost ≤ 3*ys.length+1 := by
  induction ys with
  | nil => exact Nat.le_refl _
  | cons u us ih =>
    rw [contains,List.length_cons]
    split <;> simp only <;> omega

/-- Inspect one menu cell and test the index. Charge one more unit
to decrement it when skipping a proposal. A missing position fails. -/
def chosen : List (List (Fin q)) → Nat → Fin q → Bill Bool
  | [], _, _ => ⟨false,1⟩
  | y :: _, 0, t =>
    let hit := contains t y
    ⟨hit.out,hit.cost+2⟩
  | _ :: ys, i+1, t =>
    let tail := chosen ys i t
    ⟨tail.out,tail.cost+3⟩

theorem chosen_spec (xs : List (List (Fin q))) (i : Nat) (t : Fin q) :
    (chosen xs i t).out = true ↔ ∃ ys, xs[i]? = some ys ∧ t ∈ ys := by
  induction xs generalizing i with
  | nil => simp [chosen]
  | cons y ys ih => cases i <;> simp [chosen,contains_spec,ih]

theorem chosen_cost (xs : List (List (Fin q))) (i : Nat) (t : Fin q) :
    (chosen xs i t).cost ≤ 3*(Listed.mass xs + xs.length)+1 := by
  induction xs generalizing i with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    have h := contains_cost t y
    cases i with
    | zero =>
      simp only [chosen,Listed.mass,List.map_cons,List.sum_cons,List.length_cons]
      omega
    | succ i =>
      specialize ih i
      unfold Listed.mass at ih
      simp only [chosen,Listed.mass,List.map_cons,List.sum_cons,List.length_cons]
      omega

/-- One menu inspection and one branch in addition to the scan of
the current proposal. On success no later proposal is inspected. -/
def possible : List (List (Fin q)) → Fin q → Bill Bool
  | [], _ => ⟨false,1⟩
  | y :: ys, t =>
    let hit := contains t y
    if hit.out then ⟨true,hit.cost+2⟩
    else
      let tail := possible ys t
      ⟨tail.out,hit.cost+tail.cost+2⟩

theorem possible_spec (xs : List (List (Fin q))) (t : Fin q) :
    (possible xs t).out = true ↔ ∃ ys ∈ xs, t ∈ ys := by
  induction xs with
  | nil => simp [possible]
  | cons y ys ih =>
    by_cases h : t ∈ y <;> simp [possible,contains_spec,h,ih]

theorem possible_cost (xs : List (List (Fin q))) (t : Fin q) :
    (possible xs t).cost ≤ 3*(Listed.mass xs + xs.length)+1 := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    have h := contains_cost t y
    unfold Listed.mass at ih
    simp only [possible,Listed.mass,List.map_cons,List.sum_cons,List.length_cons]
    split <;> simp only <;> omega

/-- Charge one branch for the coalition bit. Only a coalition member
uses the supplied position. -/
def test (z : Bool) (xs : List (List (Fin q))) (i : Nat) (t : Fin q) : Bill Bool :=
  let v := if z then chosen xs i t else possible xs t
  ⟨v.out,v.cost+1⟩

theorem test_spec (z : Bool) (xs : List (List (Fin q))) (i : Nat) (t : Fin q) :
    (test z xs i t).out = true ↔
      if z then (∃ ys, xs[i]? = some ys ∧ t ∈ ys) else (∃ ys ∈ xs, t ∈ ys) := by
  cases z <;> simp [test,chosen_spec,possible_spec]

theorem test_linear (z : Bool) (xs : List (List (Fin q))) (i : Nat) (t : Fin q) :
    (test z xs i t).cost ≤ 3*(Listed.mass xs + xs.length)+2 := by
  have a := chosen_cost xs i t
  have b := possible_cost xs t
  cases z <;> simp only [test,Bool.false_eq_true,if_false,if_true] <;> omega

theorem test_cost (z : Bool) (xs : List (List (Fin q))) (i : Nat) (t : Fin q) :
    (test z xs i t).cost ≤ 12*(Listed.mass xs + xs.length + 1) := by
  have := test_linear z xs i t
  omega

end ATL.Encoding.Listed.Certificate
