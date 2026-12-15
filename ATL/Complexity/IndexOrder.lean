import ATL.Encoding.Block

/-! Compare a big-endian index from its low end. A more significant
unequal pair overrides the result on the less significant suffix. -/
namespace ATL.Complexity.IndexOrder
open Encoding

def value (w : Word) := w.foldl (fun a b => 2*a+b.toNat) 0

theorem emit (n x z : Nat) (lt : x < 2^n) :
    emitBits (fun a b => 2*a+b.toNat) n x z = 2^n*z+x := by
  induction n generalizing x z with
  | zero => simp at lt; simp [emitBits,lt]
  | succ n ih =>
    rw [emitBits,Nat.pow_succ]
    rw [Nat.pow_succ] at lt
    split
    · rename_i h
      rw [ih _ _ h]
      simp [Nat.mul_assoc]
    · rw [ih _ _ (by omega)]
      simp only [Bool.toNat_true,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
      omega

theorem index {q : Nat} (i : Fin q) : value (putIndex i []) = i.val := by
  rw [value,← emitIndex_eq,emit _ _ _ (Nat.lt_of_lt_of_le i.isLt (indexWidth_fits q))]
  simp

theorem snoc (w : Word) (b : Bool) : value (w ++ [b]) = 2*value w+b.toNat := by
  simp [value]

theorem snoc_induction {motive : Word → Prop} (nil : motive [])
    (append_singleton : ∀ w b, motive w → motive (w ++ [b])) (w : Word) : motive w := by
  suffices h : ∀ u : Word, motive u.reverse by simpa using h w.reverse
  intro u
  induction u with
  | nil => exact nil
  | cons b u ih => rw [List.reverse_cons]; exact append_singleton _ _ ih

theorem unique (u v : Word) (len : u.length = v.length) (e : value u = value v) : u = v := by
  induction u using snoc_induction generalizing v with
  | nil => simpa using len.symm
  | append_singleton u b ih =>
    induction v using snoc_induction with
    | nil => simp at len
    | append_singleton v c =>
      simp only [snoc] at e
      simp only [List.length_append,List.length_cons,List.length_nil] at len
      cases b <;> cases c <;> simp only [Bool.toNat_false,Bool.toNat_true] at e <;>
        first | omega | rw [ih v (by omega) (by omega)]

theorem valid (q : Nat) (u w : Word) (len : u.length = indexWidth q) :
    (readIndex q (u ++ w)).isSome = true ↔ value u < q := by
  constructor
  · intro h
    obtain ⟨⟨a,r⟩,ok⟩ := Option.isSome_iff_exists.mp h
    have e := (readIndex_iff ..).mp ok
    rw [show putIndex a r = putIndex a [] ++ r by rw [← putIndex_append]; rfl] at e
    have eq := congrArg (List.take (indexWidth q)) e
    have size : (putIndex a []).length = indexWidth q := by simp [putIndex_length]
    rw [← len,List.take_left,len,← size,List.take_left] at eq
    rw [eq,index]
    exact a.isLt
  · intro lt
    let a : Fin q := ⟨value u,lt⟩
    have eq := unique u (putIndex a []) (by simp [putIndex_length,len]) (index a).symm
    rw [eq,← putIndex_append,List.nil_append,readIndex_putIndex]; rfl

def update (ok odd bit : Bool) := if bit == odd then ok else odd

def fits (n : Nat) (ok : Bool) (u : Word) := value u + (!ok).toNat ≤ n

theorem smaller (n : Nat) (ok b : Bool) (u : Word) :
    fits n ok (u ++ [b]) ↔ fits (n/2) (update ok (n%2 == 1) b) u := by
  have h : n%2 = 0 ∨ n%2 = 1 := by omega
  unfold fits
  rw [snoc]
  cases ok <;> cases b <;> rcases h with h | h <;> simp [h,update] <;> omega

end ATL.Complexity.IndexOrder
