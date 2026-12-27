import ATL.Complexity.SparseRank

/-! A variable with zero-based index n is named by n+1 in binary,
least significant bit first, with the leading one left implicit.
Every finite bit string denotes one name, including the empty string. -/
namespace ATL.Complexity.Sparse
open Encoding Block.Paper SingleArena
variable {k : Nat}

def number : Word → Nat
  | [] => 0
  | b::w => 2 * number w + if b then 2 else 1

def bits : Nat → Word
  | 0 => []
  | n+1 => (n%2 == 1) :: bits (n/2)
termination_by n => n
decreasing_by omega

theorem number_bits (n : Nat) : number (bits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [bits,number]
    | succ n =>
      rw [bits,number,ih (n/2) (by omega)]
      split <;> simp_all only [beq_iff_eq] <;> omega

theorem bits_number (v : Word) : bits (number v) = v := by
  induction v with
  | nil => rw [number,bits]
  | cons b v ih =>
    cases b
    · rw [number,if_neg (by decide),bits,show 2*number v%2 = 0 by omega,
        show 2*number v/2 = number v by omega,ih]
      rfl
    · rw [number,if_pos rfl,bits,show (2*number v+1)%2 = 1 by omega,
        show (2*number v+1)/2 = number v by omega,ih]
      rfl

theorem digit_bound (v : Word) : 2^v.length ≤ number v+1 ∧ number v+1 < 2^(v.length+1) := by
  induction v with
  | nil => decide
  | cons b v ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.pow_succ]
    rw [Nat.pow_succ] at ih
    rw [number]
    split <;> omega

theorem name_length (n : Nat) : (bits n).length = (n+1).log2 := by
  have a := digit_bound (bits n)
  rw [number_bits] at a
  have b := (Nat.log2_lt (by omega : n+1 ≠ 0)).mpr a.2
  have c : ¬ (n+1).log2 < (bits n).length :=
    fun h => (Nat.not_lt_of_ge a.1) ((Nat.log2_lt (by omega)).mp h)
  omega

theorem names (pos : 0 < k) (f : Expr (Fin k) Nat) :
    Satisfiable pos (rename bits f) ↔ Satisfiable pos f :=
  fresh pos (fun a b e => by simpa only [number_bits] using congrArg number e) f

end ATL.Complexity.Sparse
