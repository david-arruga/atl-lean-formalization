/-! Arithmetic indices for finite sums and products, including empty factors. -/
namespace ATL.Complexity

structure Numbering (α : Type) (size : Nat) where
  encode : α → Fin size
  decode : Fin size → α
  decode_encode : ∀ x, decode (encode x) = x
  encode_decode : ∀ i, encode (decode i) = i

namespace Numbering
variable {α β : Type} {m n : Nat}

attribute [simp] decode_encode encode_decode

def fin (n : Nat) : Numbering (Fin n) n := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

def unit : Numbering Unit 1 :=
  ⟨fun _ => 0,fun _ => (),fun _ => rfl,fun _ => Subsingleton.elim ..⟩

def transport (c : Numbering α n) (pack : β → α) (unpack : α → β)
    (l : ∀ b, unpack (pack b) = b) (r : ∀ a, pack (unpack a) = a) : Numbering β n where
  encode b := c.encode (pack b)
  decode i := unpack (c.decode i)
  decode_encode b := by simp [l]
  encode_decode i := by simp [r]

def sum (c : Numbering α m) (d : Numbering β n) : Numbering (α ⊕ β) (m+n) where
  encode
    | .inl a => (c.encode a).castAdd n
    | .inr b => Fin.natAdd m (d.encode b)
  decode i := if h : i.val < m then .inl (c.decode ⟨i.val,h⟩)
    else .inr (d.decode ⟨i.val-m,by omega⟩)
  decode_encode x := by
    cases x with
    | inl a => simp [Fin.castAdd, (c.encode a).isLt]
    | inr b => simp [Fin.natAdd]
  encode_decode i := by
    by_cases h : i.val < m <;> simp [h] <;> apply Fin.ext <;> simp <;> omega

private def pair (i : Fin m) (j : Fin n) : Fin (m*n) :=
  ⟨n*i.val+j.val, by
    have h := Nat.mul_le_mul_left n i.isLt
    rw [Nat.mul_succ, Nat.mul_comm n m] at h
    omega⟩

private theorem right_pos (i : Fin (m*n)) : 0 < n := by
  cases n with
  | zero => have := i.isLt; simp at this
  | succ => exact Nat.succ_pos _

/-- The right component varies fastest. Division occurs only for a valid
product index, which implies that the divisor is positive. -/
def prod (c : Numbering α m) (d : Numbering β n) : Numbering (α × β) (m*n) where
  encode x := pair (c.encode x.1) (d.encode x.2)
  decode i := (c.decode ⟨i.val/n,(Nat.div_lt_iff_lt_mul (right_pos i)).mpr i.isLt⟩,
    d.decode ⟨i.val%n,Nat.mod_lt _ (right_pos i)⟩)
  decode_encode x := by
    have lt := (d.encode x.2).isLt
    have pos : 0 < n := by omega
    simp [pair, Nat.mul_add_div pos, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]
  encode_decode i := by
    apply Fin.ext
    simp [pair, Nat.div_add_mod]

end Numbering
end ATL.Complexity
