import ATL.Complexity.IndexScan

/-! A work stack with its top at the largest occupied address. Reserve
a whole incoming row above the old tail, filling it downwards so that
the next pop agrees with list concatenation, including duplicates. -/
namespace ATL.Complexity.PendingStack
open IndexMemory
variable {n : Nat}

def Stores (v : Bank) : List (Fin n) → Prop
  | [] => True
  | x :: xs => v (xs.length+1) = x.val ∧ Stores v xs

theorem keep {v : Bank} {xs : List (Fin n)} (h : Stores v xs) (i y : Nat)
    (lt : xs.length < i) : Stores (put v i y) xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [Stores] at h ⊢
    rw [List.length_cons] at lt
    exact ⟨by rw [put,if_neg (by omega),h.1],ih h.2 (by omega)⟩

structure Work where
  seen : Bank
  pending : Bank
  stack : Bank

def send (w : Work) (slot key : Nat) : Work :=
  { w with pending := put w.pending key (w.pending key-1), stack := put w.stack slot key }

def fill (w : Work) (b : Nat) : List (Fin n) → Work
  | [] => w
  | x :: xs => fill (send w (xs.length+b+1) x.val) b xs

theorem above (w : Work) (b i : Nat) (xs : List (Fin n)) (h : xs.length+b < i) :
    (fill w b xs).stack i = w.stack i := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at h
    rw [fill,ih _ (by omega)]
    simp [send,put,show i ≠ xs.length+b+1 by omega]

theorem order (w : Work) (xs ys : List (Fin n)) (h : Stores w.stack ys) :
    Stores (fill w ys.length xs).stack (xs ++ ys) := by
  induction xs generalizing w with
  | nil => exact h
  | cons x xs ih =>
    rw [fill,List.cons_append,Stores,List.length_append,above _ _ _ _ (by omega)]
    exact ⟨by simp [send,put],ih _ (keep h _ _ (by omega))⟩

theorem marks (w : Work) (b : Nat) (xs : List (Fin n)) :
    (fill w b xs).seen = w.seen := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => rw [fill,ih]; rfl

theorem counts (w : Work) (b : Nat) (xs : List (Fin n)) (i : Fin n) :
    (fill w b xs).pending i.val = w.pending i.val - xs.count i := by
  induction xs generalizing w with
  | nil => simp [fill]
  | cons x xs ih =>
    rw [fill,ih]; dsimp only [send]; rw [put]
    by_cases h : x = i
    · subst x; simp [Nat.sub_sub,Nat.add_comm]
    · rw [if_neg (show i.val ≠ x.val by omega),List.count_cons_of_ne h]

end ATL.Complexity.PendingStack
