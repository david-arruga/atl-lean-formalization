import ATL.Encoding.ListedRadixBorrow

namespace ATL.Encoding.Listed.Wire.Pull.Selection
open Arithmetic Header Radix
variable {q : Nat}

/-- A borrow out of the register selects the current proposal.
The final two fields count digit visits and tests of the borrow flag. -/
def seek : List (List (Fin q)) → Word → (List (Fin q) × Nat) × Nat × Nat
  | [], _ => (([],1),0,0)
  | x :: xs, u =>
    let step := predDigits u
    if step.2.1 then ((x,1),step.2.2,1) else
      let tail := seek xs step.1
      ((tail.1.1,tail.1.2+1),step.2.2+tail.2.1,tail.2.2+1)

theorem seek_eq (xs : List (List (Fin q))) (u : Word) :
    (seek xs u).1 = pick xs (number u) := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih =>
    rw [seek]
    split
    · rename_i h
      rw [(pred_value u).1.mp h]; rfl
    · rename_i h
      have pos : 0 < number u := Nat.pos_of_ne_zero (mt (pred_value u).1.mpr h)
      simp only [ih,(pred_value u).2 pos]
      cases e : number u with
      | zero => omega
      | succ n => rfl

theorem terminal (u : Word) (h : number u = 0) : (predDigits u).2.2 = u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [cons_number] at h
    cases b <;> simp at h
    simp [predDigits,ih (by omega)]

theorem full (xs : List (List (Fin q))) (u : Word) (n : Nat)
    (value : number u = n) (ok : n < xs.length) :
    (seek xs u).2 = ((drain n u).2 + u.length,n+1) := by
  induction xs generalizing n u with
  | nil => simp at ok
  | cons x xs ih =>
    rw [seek]
    cases n with
    | zero => simp [(pred_value u).1.mpr value,terminal u value,drain]
    | succ n =>
      have pos : 0 < number u := by omega
      have ne := mt (pred_value u).1.mp (Nat.ne_of_gt pos)
      have e := (pred_value u).2 pos
      rw [value,Nat.succ_sub_one] at e
      simp only [if_neg ne,ih _ n e (Nat.lt_of_succ_lt_succ ok),drain,
        (pred_cost u).1,Nat.add_assoc]

theorem limited (xs : List (List (Fin q))) (u : Word) (n : Nat) (value : number u = n) :
    (seek xs u).2.1 ≤ (drain n u).2 + u.length ∧
    (seek xs u).2.2 = min xs.length (n+1) := by
  induction xs generalizing n u with
  | nil => simp [seek]
  | cons x xs ih =>
    cases n with
    | zero => simp [full (x :: xs) u 0 value (by simp)]
    | succ n =>
      have pos : 0 < number u := by omega
      have ne := mt (pred_value u).1.mp (Nat.ne_of_gt pos)
      have e := (pred_value u).2 pos
      rw [value,Nat.succ_sub_one] at e
      obtain ⟨le,eq⟩ := ih _ n e
      rw [(pred_cost u).1] at le
      simp only [seek,if_neg ne,drain,List.length_cons]
      constructor <;> omega

end ATL.Encoding.Listed.Wire.Pull.Selection
