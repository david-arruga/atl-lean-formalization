import ATL.Complexity.SharedEval

/-! Indexed word arrays for one direction of an adjacency index.
Slot zero is the null link. Occurrence slots start at one. Rows are
zero-based. Updates specify single-cell writes, not vector copying. -/
namespace ATL.Complexity.IndexMemory
abbrev Bank := Nat → Nat
def put (v : Bank) (i x : Nat) : Bank := fun j => if j = i then x else v j

structure Rows where
  head : Bank
  degree : Bank
  link : Bank
  item : Bank

def clear (r : Rows) (i : Nat) : Rows :=
  { r with head := put r.head i 0, degree := put r.degree i 0 }

def push (r : Rows) (slot key value : Nat) : Rows :=
  ⟨put r.head key slot,put r.degree key (r.degree key+1),
    put r.link slot (r.head key),put r.item slot value⟩

variable {n : Nat}
def Chain (r : Rows) : Nat → Nat → List (Fin n) → Prop
  | _, j, [] => j = 0
  | b, j, x :: xs =>
    0 < j ∧ j ≤ b ∧ r.item j = x.val ∧ Chain r (j-1) (r.link j) xs

theorem limit {r : Rows} {b j : Nat} {xs : List (Fin n)} (h : Chain r b j xs) :
    j ≤ b ∧ xs.length ≤ b := by
  induction xs generalizing b j with
  | nil => simp [Chain] at h; simp [h]
  | cons x xs ih =>
    rw [Chain] at h
    have := ih h.2.2.2
    rw [List.length_cons]; omega

theorem preserve (r : Rows) (k u v b j : Nat) (xs : List (Fin n))
    (h : Chain r b j xs) (lt : b < k) :
    Chain (push r k u v) b j xs := by
  induction xs generalizing b j with
  | nil => exact h
  | cons x xs ih =>
    rw [Chain] at h ⊢
    simp only [push,put,if_neg (show j ≠ k by omega)]
    exact ⟨h.1,h.2.1,h.2.2.1,ih _ _ h.2.2.2 (by omega)⟩

theorem grow {r : Rows} {b j : Nat} {xs : List (Fin n)} (h : Chain r b j xs) :
    Chain r (b+1) j xs := by
  cases xs with
  | nil => exact h
  | cons x xs =>
    rw [Chain] at h ⊢
    exact ⟨h.1,by omega,h.2.2⟩

def Represents (r : Rows) (b : Nat) (f : Fin n → List (Fin n)) :=
  ∀ i, r.degree i.val = (f i).length ∧ Chain r b (r.head i.val) (f i)

def add (f : Fin n → List (Fin n)) (u v i : Fin n) :=
  if i = u then v :: f i else f i

theorem insert {r : Rows} {b : Nat} {f : Fin n → List (Fin n)}
    (h : Represents r b f) (u v : Fin n) :
    Represents (push r (b+1) u.val v.val) (b+1) (add f u v) := by
  intro i
  obtain ⟨d,c⟩ := h i
  have p := preserve r (b+1) u.val v.val b _ _ c (by omega)
  by_cases eq : i = u
  · subst i
    rw [add,if_pos rfl]
    constructor
    · simp [push,put,d]
    · rw [Chain]
      simp only [push,put,if_true,Nat.add_sub_cancel]
      exact ⟨by omega,Nat.le_refl _,trivial,p⟩
  · have ne : i.val ≠ u.val := fun e => eq (Fin.ext e)
    rw [add,if_neg eq]
    exact ⟨by simp [push,put,ne,d],by simpa only [push,put,if_neg ne] using grow p⟩

end ATL.Complexity.IndexMemory
