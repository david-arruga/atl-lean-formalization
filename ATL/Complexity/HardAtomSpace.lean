import ATL.Complexity.HardHeaderMachine
import ATL.Complexity.LiveTarget

/-! Atom numbers and the extra bit needed for padded emission. -/
namespace ATL.Complexity.HardAtomSpace
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame HardNames HardDouble HardAccumulator
variable {c k n a : Nat} {w xs : Word} {t u : Tape}

theorem time (n a d j : Nat) (lt : j < d) :
    ((names n a d).time j).val = j := by
  simp only [names,dif_pos lt]
  rfl

theorem place (n a d j : Nat) (lt : j < d+2) :
    ((names n a d).place j).val = d+j := by
  simp only [names,dif_pos lt]
  rfl

theorem tag (n a d : Nat) (b : Branch) :
    ((names n a d).tag b).val = 2*d+(2+(branches.encode b).val) := by
  change d+(d+2+(branches.encode b).val) = _
  omega

theorem cellId (d : Nat) (x : Cell n a) :
    ((names n a d).cell x).val = 2*d+(5+((cells n a).encode x).val) := by
  change d+(d+2+(3+((cells n a).encode x).val)) = _
  omega

abbrev Room (n a k c : Nat) (w : Word) :=
  2*count n a (span k w.length) < 2^widthAt c w

theorem marked {p b : Nat} (room : 2*p < 2^b) (v : Fin p) :
    PaddedIndex.marked v < 2^b := by
  cases b with
  | zero => have := v.isLt; rw [Nat.pow_zero] at room; omega
  | succ b =>
    rw [Nat.pow_succ] at room
    exact PaddedIndex.extra_digit v (by omega)

theorem reserve (n a k m : Nat) :
    2*count n a (span k m) ≤ Stream.ceiling (n+1) (a+1) (Stream.deadline k m) := by
  let H := Stream.deadline k m
  have large : max 1 (max m ((m+2)^k)) ≤ H := (Circular.bits_spec m ((m+2)^k)).1
  have d : 2*span k m ≤ Circular.width H := by unfold span Circular.width; omega
  have cells : cellCount n a ≤ cellCount (n+1) (a+1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have size : 1 ≤ cellCount (n+1) (a+1) := Nat.mul_pos (by omega) (by omega)
  have lo : Circular.width H + cellCount (n+1) (a+1) ≤ claims (n+1) (a+1) H := by
    have big : 1 ≤ Circular.width H := by unfold Circular.width; omega
    have x := Nat.mul_le_mul_left (Circular.width H) size
    have y := Nat.mul_le_mul_right (cellCount (n+1) (a+1)) big
    have z := Nat.mul_le_mul_right (Circular.width H * cellCount (n+1) (a+1))
      (show 2 ≤ H+1 by omega)
    rw [Nat.mul_one] at x
    rw [Nat.one_mul] at y
    unfold claims
    omega
  change _ ≤ Stream.ceiling (n+1) (a+1) H
  unfold Stream.ceiling stateCount count
  have := show 8 ≤ Circular.width H by unfold Circular.width; omega
  omega

end ATL.Complexity.HardAtomSpace
