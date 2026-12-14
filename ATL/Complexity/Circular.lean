import ATL.Complexity.CellClaim

/-! Circular coordinates for a computation of at most H ticks. The signed
representatives put the discontinuity halfway around the tape from zero. -/
namespace ATL.Complexity.Circular

abbrev width (H : Nat) := 4 * (H + 1)
abbrev Index (H : Nat) := Fin (width H)

theorem width_clock (d : Nat) : width (2^d - 1) = 2^(d+2) := by
  have := Nat.two_pow_pos d
  rw [Nat.pow_add]
  unfold width
  omega

def addr (H : Nat) (z : Int) : Index H :=
  ⟨(z % (width H : Int)).toNat, by
    have := Int.emod_lt_of_pos z (b := width H) (by unfold width; omega)
    unfold width at *
    omega⟩

variable {H : Nat}

def pos (i : Index H) : Int :=
  if i.val < 2 * (H + 1) then i.val else (i.val : Int) - width H

def left (i : Index H) : Index H := addr H ((i.val : Int) - 1)
def right (i : Index H) : Index H := addr H ((i.val : Int) + 1)

theorem addr_pos (i : Index H) : addr H (pos i) = i := by
  apply Fin.ext
  have h : (i.val : Int) < width H := by exact_mod_cast i.isLt
  simp only [addr, pos]
  split <;> simp only [Int.toNat_natCast, Int.sub_emod_right, Int.emod_eq_of_lt (by omega : (0:Int) ≤ i.val) h]

theorem pos_injective {i j : Index H} (e : pos i = pos j) : i = j := by
  rw [← addr_pos i, e, addr_pos]

theorem pos_addr {z : Int} (lo : -(H : Int) ≤ z) (hi : z ≤ H) :
    pos (addr H z) = z := by
  have h : z % (width H : Int) = if z < 0 then z + width H else z := by
    split
    · rw [← Int.add_emod_right, Int.emod_eq_of_lt] <;> unfold width <;> omega
    · exact Int.emod_eq_of_lt (by omega) (by unfold width; omega)
  simp only [pos, addr, h, width]
  repeat' first | omega | split

theorem addr_injective {x y : Int} (hx : -(H : Int) ≤ x ∧ x ≤ H)
    (hy : -(H : Int) ≤ y ∧ y ≤ H) (e : addr H x = addr H y) : x = y := by
  rw [← pos_addr hx.1 hx.2, e, pos_addr hy.1 hy.2]

theorem left_val (i : Index H) :
    (left i).val = if i.val = 0 then width H - 1 else i.val - 1 := by
  simp only [left, addr]
  split
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt] <;> unfold width <;> omega
  · rw [Int.emod_eq_of_lt] <;> omega

theorem right_val (i : Index H) :
    (right i).val = if i.val + 1 = width H then 0 else i.val + 1 := by
  simp only [right, addr]
  split
  · rw [show (i.val : Int) + 1 = width H by omega, Int.emod_self]; rfl
  · rw [Int.emod_eq_of_lt] <;> omega

theorem left_right (i : Index H) : left (right i) = i := by
  apply Fin.ext
  rw [left_val, right_val]
  repeat' first | omega | split

theorem right_left (i : Index H) : right (left i) = i := by
  apply Fin.ext
  rw [right_val, left_val]
  repeat' first | omega | split

def Outside (H : Nat) (z : Int) : Prop := z < -(H : Int) ∨ (H : Int) < z

theorem left_boundary (i : Index H) :
    pos (left i) = pos i - 1 ∨ (Outside H (pos (left i)) ∧ Outside H (pos i - 1)) := by
  have h := i.isLt
  simp only [Outside, pos, left_val]
  unfold width at *
  repeat' first | omega | split

theorem right_boundary (i : Index H) :
    pos (right i) = pos i + 1 ∨ (Outside H (pos (right i)) ∧ Outside H (pos i + 1)) := by
  have h := i.isLt
  simp only [Outside, pos, right_val]
  unfold width at *
  repeat' first | omega | split

end ATL.Complexity.Circular
