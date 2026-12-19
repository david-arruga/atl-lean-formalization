import ATL.Encoding.ListedRegisterReader

namespace ATL.Encoding.Listed.Wire.Pull.Header
open Arithmetic Local

/-- Least significant digit first. The counter grows on overflow.
The charge includes the first non-carry position or a new high digit. -/
def inc : Word → Word × Nat
  | [] => ([true],1)
  | false :: u => (true :: u,1)
  | true :: u =>
    let r := inc u
    (false :: r.1,r.2+1)

def ones : Word → Nat
  | [] => 0
  | b :: u => b.toNat + ones u

theorem inc_value (u : Word) : number (inc u).1 = number u + 1 := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp [inc,cons_number,ih] <;> omega

theorem potential (u : Word) :
    (inc u).2 + ones (inc u).1 = ones u + 2 := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp [inc,ones] <;> omega

theorem growth (u : Word) : (inc u).1.length ≤ u.length+1 := by
  induction u with
  | nil => decide
  | cons b u ih => cases b <;> simp [inc,ih]

def Minimal (u : Word) := ∀ n : Nat, number u < 2^n → u.length ≤ n

theorem minimal_inc (u : Word) (h : Minimal u) : Minimal (inc u).1 := by
  induction u with
  | nil =>
    intro n e
    cases n with
    | zero => contradiction
    | succ n => exact Nat.succ_le_succ (Nat.zero_le _)
  | cons b u ih =>
    intro n e
    rw [inc_value,cons_number] at e
    cases b with
    | false =>
      change (false :: u).length ≤ n
      apply h
      rw [cons_number]; omega
    | true =>
      simp only [Bool.toNat_true] at e
      cases n with
      | zero => simp at e
      | succ n =>
        rw [Nat.pow_succ] at e
        have tail : Minimal u := by
          intro k hk
          have a := h (k+1) (by rw [cons_number,Nat.pow_succ]; simp; omega)
          simpa using a
        exact Nat.succ_le_succ (ih tail n (by rw [inc_value]; omega))

structure Counter where
  digits : Word := []
  visits : Nat := 0
  deriving Repr, DecidableEq

def advance (c : Counter) : Counter :=
  let v := inc c.digits
  ⟨v.1,c.visits+v.2⟩

def build : Nat → Counter
  | 0 => {}
  | n+1 => advance (build n)

theorem value_build (n : Nat) : number (build n).digits = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [build,advance,inc_value,ih]

theorem minimal_build (n : Nat) : Minimal (build n).digits := by
  induction n with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ n ih => exact minimal_inc _ ih

theorem visits_exact (n : Nat) :
    (build n).visits + ones (build n).digits = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [build,advance]
    have := potential (build n).digits
    omega

theorem size_build (n : Nat) : (build n).digits.length ≤ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.le_trans (growth _) (Nat.succ_le_succ ih)

end ATL.Encoding.Listed.Wire.Pull.Header
