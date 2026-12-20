import ATL.Encoding.ListedPickRegister

namespace ATL.Encoding.Listed.Wire.Pull.Selection
open Header Radix
variable {q : Nat}

/-- Reserve n successor cases and one base case for register initialization.
List inspections remain in the original receipt. -/
def lookup (xs : List (List (Fin q))) (n : Nat) :=
  let c := Header.build n
  let t := seek xs c.digits
  (t.1,n+1+c.visits+t.2.1+t.2.2)

theorem lookup_eq (xs : List (List (Fin q))) (n : Nat) :
    (lookup xs n).1 = pick xs n := by simp [lookup,seek_eq,value_build]

theorem selected (xs : List (List (Fin q))) (i : Fin xs.length) :
    (lookup xs i.val).1 = (xs.get i,i.val+1) := by rw [lookup_eq,pick_spec]

theorem exhausted (xs : List (List (Fin q))) (n : Nat) (h : xs.length ≤ n) :
    (lookup xs n).1 = ([],xs.length+1) := by
  rw [lookup_eq]
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero => simp at h
    | succ n => simp [pick,ih n (Nat.le_of_succ_le_succ h)]

theorem width (xs : List (List (Fin q))) (i : Fin xs.length) :
    (Header.build i.val).digits.length ≤ indexWidth xs.length := by
  apply minimal_build
  rw [value_build]
  exact Nat.lt_of_lt_of_le i.isLt (indexWidth_fits _)

def price (n : Nat) := 2*(n+1) + 2*visits n + (Header.build n).digits.length

theorem exact_price (xs : List (List (Fin q))) (n : Nat) (h : n < xs.length) :
    (lookup xs n).2 = price n := by
  simp only [lookup,full xs _ n (value_build n) h,down_visits,price,visits]
  omega

theorem ceiling (xs : List (List (Fin q))) (n : Nat) :
    (lookup xs n).2 ≤ price n := by
  obtain ⟨le,eq⟩ := limited xs _ n (value_build n)
  rw [down_visits] at le
  unfold visits at le
  simp only [lookup,price,visits]
  omega

theorem linear (n : Nat) : price n ≤ 7*n+2 := by
  have := visits_le n
  have := size_build n
  unfold price
  omega

end ATL.Encoding.Listed.Wire.Pull.Selection
