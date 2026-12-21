import ATL.Encoding.ListedProjectRound

namespace ATL.Encoding.Listed.Wire.Pull.Project.Resolve
open Forward Stack
variable {k p q : Nat}

open Arithmetic ATL.Complexity.IndexOrder

def word (q n : Nat) := (prepare (indexWidth q) n).reverse

theorem word_value (n : Nat) (lt : n < 2^indexWidth q) : value (word q n) = n :=
  prepare_value _ _ lt

theorem representation (u : Word) (len : u.length = indexWidth q) :
    word q (number u) = u.reverse := by
  apply ATL.Complexity.IndexOrder.unique
  · simp [word,prepare_size,len]
  · have h := Arithmetic.width u.reverse
    rw [List.length_reverse,len] at h
    exact word_value _ h

theorem ones (n : Nat) : number (marks n) + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [marks_succ,cons_number,Bool.toNat_true,Nat.pow_succ]
    omega

theorem wrap (u : Word) (z : number u = 0) : (predDigits u).1 = marks u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [cons_number] at z
    cases b
    · simp [predDigits,ih (by omega),marks_succ]
    · simp at z

theorem reverse_marks (n : Nat) : (marks n).reverse = marks n := by simp [marks]

def take (xs : List (List (Fin q))) (u : Word) (v : List Word) :=
  if common xs u then u::v else v

def winners (xs : List (List (Fin q))) : Nat → List Word
  | 0 => []
  | n+1 => take xs (word q n) (winners xs n)

theorem members (xs : List (List (Fin q))) (n : Nat) (u : Word) :
    u ∈ winners xs n ↔ common xs u = true ∧ ∃ i < n, word q i = u := by
  induction n with
  | zero => simp [winners]
  | succ n ih =>
    rw [winners,take]
    split <;> simp only [List.mem_cons,ih] <;> grind

theorem distinct (xs : List (List (Fin q))) (n : Nat) (le : n ≤ 2^indexWidth q) :
    (winners xs n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [winners,take]
    split
    · refine List.nodup_cons.mpr ⟨?_,ih (by omega)⟩
      intro h
      obtain ⟨_,i,lt,e⟩ := (members ..).mp h
      have := congrArg value e
      rw [word_value _ (by omega),word_value _ (by omega)] at this
      omega
    · exact ih (by omega)

def hits (xs : List (List (Fin q))) := winners xs (2^indexWidth q)

end ATL.Encoding.Listed.Wire.Pull.Project.Resolve
