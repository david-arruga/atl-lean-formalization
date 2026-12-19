import ATL.Encoding.ListedHeaderExact

namespace ATL.Encoding.Listed.Wire.Pull.Header
open Arithmetic Local

/-- Reusing the inclusive bound removes the repeated halving, parity,
decrement and bound-list charges. Keep the nonzero guard conservative. -/
def reuse (W n : Nat) := (3*W+2)*n

theorem saving (W n : Nat) :
    reuse W n + (3*W+1)*n = (uniform n).reserve W := by
  rw [reserve_eq,reuse,← Nat.add_mul]
  congr 1
  omega

theorem cached_pairs {q : Nat} (c : Cache q) (u : Word) (len : u.length = c.size) :
    (compareDigits (accumulate u).digits c.top true).2 = c.size := by
  rw [c.top_eq,c.size_eq]
  exact check_cost q u (len.trans c.size_eq)

theorem covered_shift {q B : Nat} (c : Cache q) (u : Word) (len : u.length = c.size)
    (le : q ≤ B) :
    (register q u).2 + (compareDigits (accumulate u).digits c.top true).2 ≤
      reuse (indexWidth B+1) c.size := by
  rw [cached_pairs c u len,register_eq _ _ (len.trans c.size_eq),c.size_eq,reuse]
  have h := Nat.mul_le_mul_right (indexWidth q) (domain_width q B le).1
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
  omega

/-- The extra B sweeps cover the natural counter kept for dependent
types. They are separate from binary carries and header bit pulls. -/
def reserved (w : Word) :=
  let t := execute w
  let W := indexWidth w.length + 1
  t.1.total + reuse W t.1.work.indexCells + t.2 + W*w.length

theorem successor_width (B n : Nat) (lt : n < B) :
    n+1 < 2^(indexWidth B+1) := (domain_width (n+1) B lt).2

theorem balance (w : Word) :
    reserved w + (3*(indexWidth w.length+1)+1)*(execute w).1.work.indexCells =
      total w + (indexWidth w.length+1)*w.length := by
  simp only [reserved,total,Arithmetic.budget,← saving]
  omega

theorem overhead (w : Word) :
    reserved w ≤ (executeJ w).total + (4*indexWidth w.length+10)*w.length := by
  simp only [reserved,receipt_eq,reuse]
  have h := Nat.mul_le_mul_left (3*(indexWidth w.length+1)+2) (cells_input w)
  have := extra_bound w
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at h ⊢
  omega

theorem bad_bound (w : Word) (bad : decode w = none) :
    reserved w ≤ (4*indexWidth w.length+27)*w.length+2 := by
  have b := overhead w
  have := malformed_bound w bad
  rw [Nat.add_mul] at b ⊢
  omega

theorem global_bound (w : Word) :
    reserved w ≤ 2^(4*w.length+6) + (4*indexWidth w.length+24)*w.length := by
  have b := overhead w
  have := arbitrary w
  rw [Nat.add_mul] at b ⊢
  omega

end ATL.Encoding.Listed.Wire.Pull.Header
