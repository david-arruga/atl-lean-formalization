import ATL.Satisfiability.Elimination

/-! Short-circuit cost semantics for calls to the signed matching predicate.
One unit is one candidate/profile test. The internal cost of Matches and
the cost of constructing the lists that are scanned are separate. -/
namespace ATL.TypeElimination.MatchingCost
open Voting
variable {n p : Nat}

private def first (test : α → Bool) : List α → Option α × Nat
  | [] => (none, 0)
  | x :: xs =>
    if test x then (some x, 1) else
      let tail := first test xs
      (tail.1, tail.2 + 1)

private theorem first_value (test : α → Bool) (xs : List α) :
    (first test xs).1 = xs.find? test := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : test x <;> simp [first, List.find?, h, ih]

private theorem first_any (test : α → Bool) (xs : List α) :
    (first test xs).1.isSome = xs.any test := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : test x <;> simp [first, h, ih]

private theorem first_bound (test : α → Bool) (xs : List α) :
    (first test xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => cases h : test x <;> simp [first, h] <;> omega

private def every (test : α → Bool × Nat) : List α → Bool × Nat
  | [] => (true, 0)
  | x :: xs =>
    let head := test x
    if head.1 then
      let tail := every test xs
      (tail.1, head.2 + tail.2)
    else (false, head.2)

private theorem every_value (test : α → Bool × Nat) (xs : List α) :
    (every test xs).1 = xs.all (fun x => (test x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (test x).1 <;> simp [every, h, ih]

private theorem every_bound (test : α → Bool × Nat) (xs : List α) (cap : Nat)
    (bound : ∀ x, (test x).2 ≤ cap) : (every test xs).2 ≤ xs.length * cap := by
  induction xs with
  | nil => simp [every]
  | cons x xs ih =>
    have := bound x
    cases h : (test x).1 <;> simp [every, h, Nat.succ_mul] <;> omega

variable (root : InputFormula n p) (e : Eventuality n p) (rows : List (List (InputFormula n p)))

private def scanCell (prev : Fin rows.length → Bool) (i : Fin rows.length) (v : RootProfile root) :=
  let hit := first (fun j : Fin rows.length => decide (Matches root rows[i.val] rows[j.val] v) && prev j)
    (List.finRange rows.length)
  (hit.1.isSome, hit.2)

/-- Result and number of matching calls for a single output cell, using the
already constructed direction list just as in the bulk update. -/
def cell (ds : List (RootProfile root)) (prev : Fin rows.length → Bool) (i : Fin rows.length) :
    Bool × Nat :=
  if e.claim ∉ rows[i.val] then (false, 0)
  else if e.goal ∈ rows[i.val] then (true, 0)
  else if Eventuality.pending e rows[i.val] && !ds.isEmpty then every (scanCell root rows prev i) ds
  else (false, 0)

theorem cell_spec (ds : List (RootProfile root)) (prev : Fin rows.length → Bool) (i : Fin rows.length) :
    (cell root e rows ds prev i).1 = Eventuality.growWith root e rows ds prev i ∧
    (cell root e rows ds prev i).2 ≤ ds.length * rows.length := by
  have cap (v : RootProfile root) : (scanCell root rows prev i v).2 ≤ rows.length := by
    simpa [scanCell] using first_bound
      (fun j : Fin rows.length => decide (Matches root rows[i.val] rows[j.val] v) && prev j)
      (List.finRange rows.length)
  have bound := every_bound (scanCell root rows prev i) ds _ cap
  by_cases hc : e.claim ∈ rows[i.val]
  · by_cases hg : e.goal ∈ rows[i.val]
    · simp [cell, Eventuality.growWith, hc, hg]
    · cases h : (Eventuality.pending e rows[i.val] && !ds.isEmpty) <;>
        simp [cell, Eventuality.growWith, hc, hg, h, every_value, scanCell, first_any, bound]
  · simp [cell, Eventuality.growWith, hc]

theorem cell_profile_bound (prev : Fin rows.length → Bool) (i : Fin rows.length) :
    (cell root e rows (Eventuality.directions root e) prev i).2 ≤
      (2 * (slots root).length) ^ n * rows.length :=
  Nat.le_trans (cell_spec ..).2 (Nat.mul_le_mul_right _ (Eventuality.directions_length_le ..))

private def scanNext (parent : List (InputFormula n p)) (j : RootDigits root) : Bool × Nat :=
  if hm : 0 < (slots root).length then
    let v := signedVotes (ownerOf root) hm j
    let hit := first (fun child => decide (Matches root parent child v)) rows
    (hit.1.isSome, hit.2)
  else (rows.head?.isSome, 0)

private theorem scanNext_value (parent : List (InputFormula n p)) (j : RootDigits root) :
    (scanNext root rows parent j).1 = (selectChild root parent rows j).isSome := by
  unfold scanNext selectChild
  split <;> simp [first_value, chooseSuccessor]

private theorem scanNext_bound (parent : List (InputFormula n p)) (j : RootDigits root) :
    (scanNext root rows parent j).2 ≤ (if (slots root).length = 0 then 0 else rows.length) := by
  unfold scanNext
  split
  · rename_i hm
    simp [Nat.ne_of_gt hm, first_bound]
  · rename_i hm
    simp

/-- Instrumented next test, with one scan per visited legal joint profile. -/
def next (parent : List (InputFormula n p)) : Bool × Nat :=
  let k := (slots root).length + (slots root).length + 1
  every (fun i => scanNext root rows parent (MoveTable.profileOfIndex (k := k) (by omega) i))
    (List.finRange (k ^ n))

theorem next_spec (parent : List (InputFormula n p)) :
    (next root rows parent).1 = survivesNext root parent rows ∧
    (next root rows parent).2 ≤ (2 * (slots root).length + 1) ^ n *
      (if (slots root).length = 0 then 0 else rows.length) := by
  constructor
  · simp [next, every_value, scanNext_value, survivesNext]
  · unfold next
    apply Nat.le_trans (every_bound _ _ _ (fun i => scanNext_bound root rows parent _))
    simp [Nat.two_mul]

end ATL.TypeElimination.MatchingCost
