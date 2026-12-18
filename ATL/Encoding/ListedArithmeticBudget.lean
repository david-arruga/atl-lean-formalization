import ATL.Encoding.ListedArithmeticPass

namespace ATL.Encoding.Listed.Wire.Pull.Arithmetic
open ATL.Complexity.IndexOrder

open Local

/-- A positive unary header read at any offset fits the original input.
No validity premise on the rest of the frame is needed. -/
theorem header_cap (before w r : Word) (q : Block.Positive)
    (h : (positive w).out.1 = some (q,r)) :
    q.val ≤ (before ++ w).length := by
  rw [(positive_ok w).erase] at h
  rw [(Field.positive.exactRead ..).mp h]
  simp only [Field.positive,Block.positive,List.length_append,putHeader_length]
  omega

theorem domain_width (q B : Nat) (le : q ≤ B) :
    indexWidth q ≤ indexWidth B ∧ q < 2^(indexWidth B+1) := by
  have cap := Nat.le_trans le (indexWidth_fits B)
  refine ⟨(indexWidth_le_iff ..).mpr ⟨indexWidth_pos _,cap⟩,?_⟩
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos (indexWidth B)
  omega

theorem register_bounds (q B : Nat) (le : q ≤ B) (u v : Word) (b : Bool)
    (len : (u ++ b :: v).length = indexWidth q) :
    let W := indexWidth B
    (accumulate u).number < 2^W ∧ 2*(accumulate u).number < 2^W ∧
    (push (accumulate u) b).number < 2^W ∧ q-1 < 2^W ∧ q < 2^(W+1) := by
  obtain ⟨hw,hq⟩ := domain_width q B le
  have cap := Nat.pow_le_pow_right (n := 2) (by decide) hw
  obtain ⟨a,c,d⟩ := prefix_width q u v b len
  exact ⟨Nat.lt_of_lt_of_le a cap,Nat.lt_of_lt_of_le c cap,Nat.lt_of_lt_of_le d cap,
    Nat.lt_of_lt_of_le (bound_width q) cap,hq⟩

/-- Reservation in digit positions. Allow a full register sweep for each
shift, addition, halving and parity extraction, two more for decrement
and zero testing, one pair comparison and two digit list cells.
The last two register sweeps are reserved per digit, even though the
bound is decremented and tested only once per complete field. -/
def Counts.reserve (c : Counts) (W : Nat) :=
  W * (c.shifts + c.additions + c.halves + c.parities + 2*c.shifts) +
    c.comparisons + c.shifts + c.halves

theorem reserve_eq (n W : Nat) :
    (uniform n).reserve W = (6*W+3)*n := by
  simp only [Counts.reserve,uniform,Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
  rw [← Nat.mul_assoc W 2 n,Nat.mul_comm W 2,Nat.mul_assoc]
  omega

theorem additive (x y : Work) (W : Nat) :
    (uniform (add x y).indexCells).reserve W =
      (uniform x.indexCells).reserve W + (uniform y.indexCells).reserve W := by
  simp only [add,reserve_eq,Nat.mul_add]

theorem field_reserve (q W : Nat) (u : Word) :
    (observeField q u).2.reserve W =
      if indexWidth q ≤ u.length then (6*W+3)*indexWidth q else 0 := by
  rw [field_eq,index_cells]
  split <;> simp [reserve_eq]

def budget (B : Nat) (r : Receipt) :=
  r.total + (uniform r.work.indexCells).reserve (indexWidth B + 1)

theorem reserve_bound (u : Word) :
    budget u.length (executeJ u) ≤
      (executeJ u).total + (6*(indexWidth u.length+1)+3)*u.length := by
  rw [budget,reserve_eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (cells_input u)) _

theorem malformed (u : Word) (bad : decode u = none) :
    budget u.length (executeJ u) ≤ (6*indexWidth u.length+26)*u.length + 2 := by
  have h := reserve_bound u
  have b := malformed_bound u bad
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at h ⊢
  omega

theorem all_words (u : Word) :
    budget u.length (executeJ u) ≤
      2^(4*u.length+6) + (6*indexWidth u.length+23)*u.length := by
  have h := reserve_bound u
  have b := arbitrary u
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at h ⊢
  omega

end ATL.Encoding.Listed.Wire.Pull.Arithmetic
