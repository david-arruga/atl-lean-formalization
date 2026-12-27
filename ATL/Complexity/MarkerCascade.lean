import ATL.Complexity.MarkerTransferOne

/-! Aggregate cost for three independent transductions, including the lengths of both intermediate words. This does not assume closure of the one-transducer representation. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

namespace Single

def Run {a n : Nat} (T : Transducer n a) (w u : Word) (t : Nat) :=
  T.FirstHalt w t ∧ T.output w t = u

theorem limit {n a : Nat} {T : Transducer n a} {w u : Word} {t : Nat}
    (h : Run T w u t) : u.length ≤ t := by
  rw [← h.2]
  exact T.output_length w t

theorem bill {x y t b c i j l : Nat} (N : Nat)
    (u : t ≤ (N+2)^i) (p : x ≤ t) (v : b ≤ (x+2)^j)
    (q : y ≤ b) (w : c ≤ (y+2)^l) :
    t+b+c+x+y ≤ (N+2)^(i+(i+2)*j+((i+2)*j+2)*l+3) := by
  let D := N+2
  have pos : 0 < D := by unfold D; omega
  have inc (z e : Nat) (h : z ≤ D^e) : z+2 ≤ D^(e+2) := by
    have a : 1 ≤ D^e := Nat.pow_pos pos
    have m := Nat.mul_le_mul_left (D^e) (show 4 ≤ D^2 from
      Nat.pow_le_pow_left (show 2 ≤ D by unfold D; omega) 2)
    rw [Nat.pow_add]; omega
  let J := (i+2)*j
  let L := (J+2)*l
  have d : b ≤ D^J := by
    rw [show J = (i+2)*j from rfl,Nat.pow_mul]
    exact Nat.le_trans v (Nat.pow_le_pow_left (inc x i (Nat.le_trans p u)) j)
  have e : c ≤ D^L := by
    rw [show L = (J+2)*l from rfl,Nat.pow_mul]
    exact Nat.le_trans w (Nat.pow_le_pow_left (inc y J (Nat.le_trans q d)) l)
  have m (r : Nat) (h : r ≤ i+J+L) := Nat.pow_le_pow_right pos h
  have a : t ≤ D^(i+J+L) := Nat.le_trans u (m i (by omega))
  have g := Nat.le_trans d (m J (by omega))
  have f := Nat.le_trans e (m L (by omega))
  have z := Nat.mul_le_mul_left (D^(i+J+L)) (show 8 ≤ D^3 from
    Nat.pow_le_pow_left (show 2 ≤ D by unfold D; omega) 3)
  change _ ≤ D^(i+J+L+3)
  rw [Nat.pow_add]; omega

end Single

end ATL.Complexity.Marker
