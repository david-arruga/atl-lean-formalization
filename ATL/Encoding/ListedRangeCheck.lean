import ATL.Encoding.ListedAccumulator

namespace ATL.Encoding.Listed.Wire.Pull.Arithmetic
open ATL.Complexity.IndexOrder

/-- Little-endian representation of the inclusive upper bound.
Each step extracts the parity and halves the remaining bound. -/
def prepare : Nat → Nat → Word
  | 0, _ => []
  | n+1, m => (m%2 == 1) :: prepare n (m/2)

theorem prepare_size (n m : Nat) : (prepare n m).length = n := by
  induction n generalizing m <;> simp [prepare, *]

theorem prepare_value (n m : Nat) (lt : m < 2^n) :
    value (prepare n m).reverse = m := by
  induction n generalizing m with
  | zero =>
    simp at lt
    subst m
    rfl
  | succ n ih =>
    rw [Nat.pow_succ] at lt
    rw [prepare,List.reverse_cons,snoc,ih _ (by omega)]
    cases e : (m%2 == 1) <;> simp at e ⊢ <;> omega

def limit (q : Nat) := prepare (indexWidth q) (q-1)

theorem bound_width (q : Nat) : q-1 < 2^indexWidth q := Nat.lt_log2_self

theorem limit_value (q : Nat) : value (limit q).reverse = q-1 :=
  prepare_value _ _ (bound_width q)

/-- Higher digits override the answer on less significant digits.
Length mismatches fail. The counter records compared pairs. -/
def compareDigits : Word → Word → Bool → Bool × Nat
  | [], [], ok => (ok,0)
  | b :: u, c :: v, ok =>
    let t := compareDigits u v (update ok c b)
    (t.1,t.2+1)
  | _, _, _ => (false,0)

theorem pairs (u v : Word) (ok : Bool) :
    (compareDigits u v ok).2 = min u.length v.length := by
  induction u generalizing v ok with
  | nil => cases v <;> simp [compareDigits]
  | cons b u ih =>
    cases v with
    | nil => simp [compareDigits]
    | cons c v => simp only [compareDigits,ih,List.length_cons]; omega

theorem compare_spec (u : Word) (m : Nat) (lt : m < 2^u.length) (ok : Bool) :
    (compareDigits u.reverse (prepare u.length m) ok).1 = true ↔ ATL.Complexity.IndexOrder.fits m ok u := by
  induction u using snoc_induction generalizing m ok with
  | nil =>
    simp at lt
    subst m
    unfold ATL.Complexity.IndexOrder.fits
    cases ok <;> decide
  | append_singleton u b ih =>
    simp only [List.length_append,List.length_singleton,Nat.pow_succ] at lt
    rw [smaller,List.reverse_append,List.length_append,List.length_singleton,prepare]
    exact ih _ (by omega) _

def check (q : Nat) (x : Acc) := compareDigits x.digits (limit q) true

theorem check_ok (q : Nat) (u : Word) (len : u.length = indexWidth q) :
    (check q (accumulate u)).1 = true ↔ value u ≤ q-1 := by
  rw [check,representation,limit,← len]
  have lt := bound_width q
  rw [← len] at lt
  simpa [ATL.Complexity.IndexOrder.fits] using compare_spec u _ lt true

theorem check_cost (q : Nat) (u : Word) (len : u.length = indexWidth q) :
    (check q (accumulate u)).2 = indexWidth q := by
  simp [check,representation,pairs,limit,prepare_size,len]

end ATL.Encoding.Listed.Wire.Pull.Arithmetic
