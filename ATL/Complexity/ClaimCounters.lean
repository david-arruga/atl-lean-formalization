import ATL.Complexity.ClaimAccess
import ATL.Complexity.LengthRegister

/-! Uniform bounds for the numeric loop limits in the claim-game stream.
The transducer implementation must still account for all temporary storage. -/
namespace ATL.Complexity.ClaimGame.Stream
open Circular Encoding

private def Poly (f : Nat → Nat) := ∃ d : Nat, ∀ m, f m ≤ (m+2)^d

private theorem constant (c : Nat) : Poly (fun _ => c) :=
  ⟨c,fun _ => Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left (by omega) _)⟩

private theorem plus {f g : Nat → Nat} (hf : Poly f) (hg : Poly g) :
    Poly (fun m => f m + g m) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  refine ⟨max i j + 1,fun m => ?_⟩
  have a := Nat.le_trans (hi m) (Nat.pow_le_pow_right (by omega) (Nat.le_max_left i j))
  have b := Nat.le_trans (hj m) (Nat.pow_le_pow_right (by omega) (Nat.le_max_right i j))
  rw [Nat.pow_succ]
  exact Nat.le_trans (by omega : f m + g m ≤ (m+2)^(max i j) * 2)
    (Nat.mul_le_mul_left _ (by omega))

private theorem times {f g : Nat → Nat} (hf : Poly f) (hg : Poly g) :
    Poly (fun m => f m * g m) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  exact ⟨i+j,fun m => by rw [Nat.pow_add]; exact Nat.mul_le_mul (hi m) (hj m)⟩

def deadline (k m : Nat) := horizon (bits m ((m+2)^k))

private theorem width_poly (k : Nat) : Poly (fun m => width (deadline k m)) := by
  refine ⟨8 + (k+1),fun m => Nat.le_trans (bits_spec m ((m+2)^k)).2 ?_⟩
  apply Nat.le_trans _ (absorb_coefficient 8 (k+1) m)
  apply Nat.mul_le_mul_left
  have a : (m+2)^k ≤ (m+2)^(k+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have b : m+2 ≤ (m+2)^(k+1) := by
    simpa using Nat.pow_le_pow_right (n := m+2) (by omega) (show 1 ≤ k+1 by omega)
  omega

/-- A common ceiling for the state and move loops, unary fields and
potential input positions. The second copy of the state count reserves
room for a high marker bit in fixed-width successor fields. -/
def ceiling (n a H : Nat) :=
  2 * stateCount n a H + rootCount n a H + tripleCount n a + 3 + width H

theorem limits {n a H : Nat} (s : Node n a H) :
    stateCount n a H ≤ ceiling n a H ∧ ownerCount s ≤ ceiling n a H ∧
    (∀ p, moves s p ≤ ceiling n a H) ∧
    (∀ j, request s = some j → j < ceiling n a H) := by
  unfold ceiling
  have own : menu s ≤ rootCount n a H + tripleCount n a + 3 := by
    cases s <;> simp only [menu] <;> omega
  rw [ownerCount_eq]
  refine ⟨by omega,by omega,?_,?_⟩
  · intro p
    unfold moves
    split <;> omega
  · intro j h
    unfold request at h
    split at h
    · rename_i i _ _
      cases h
      omega
    · contradiction

theorem ceiling_poly (n a k : Nat) : ∃ d : Nat, ∀ m, ceiling n a (deadline k m) ≤ (m+2)^d := by
  have w := width_poly k
  have h : Poly (deadline k) := by
    obtain ⟨d,hd⟩ := width_poly k
    exact ⟨d,fun m => Nat.le_trans (by simp only [width]; omega) (hd m)⟩
  have c := times (plus h (constant 1)) (times w (constant (cellCount n a)))
  have j := times h (times w (constant (tripleCount n a)))
  have q := plus (constant 3) (plus c j)
  have r := times w (constant ((3+a)*n))
  exact plus (plus (plus (plus (times (constant 2) q) r) (constant (tripleCount n a))) (constant 3)) w

/-- The extra bit allows the counter to reach its terminal value. -/
theorem counter_bits (n a k : Nat) :
    ∃ c : Nat, ∀ m, ceiling n a (deadline k m) < 2^(c * (m+2).log2) := by
  obtain ⟨d,hd⟩ := ceiling_poly n a k
  refine ⟨2*(d+1),fun m => ?_⟩
  have pos : 1 ≤ (m+2).log2 := Nat.le_of_not_gt fun h => by
    have := (Nat.log2_lt (by omega : m+2 ≠ 0)).mp h
    omega
  have bound : m+2 ≤ 2^(2*(m+2).log2) :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ (m+2)^d := hd m
    _ < (m+2)^(d+1) := by
      rw [Nat.pow_succ]
      have := Nat.pow_pos (show 0 < m+2 by omega) (n := d)
      exact Nat.lt_of_lt_of_le (by omega : (m+2)^d < (m+2)^d * 2)
        (Nat.mul_le_mul_left _ (by omega))
    _ ≤ (2^(2*(m+2).log2))^(d+1) := Nat.pow_le_pow_left bound _
    _ = _ := by rw [← Nat.pow_mul]; congr 1; ac_rfl

/-- One padding digit also handles the zero-width encoding of length zero.
The multiplier depends only on the source machine sizes and exponent. -/
theorem measured_capacity (n a k : Nat) :
    ∃ c : Nat, ∀ m, let d := (LengthRegister.bits m).length
      ceiling n a (deadline k m) < 2^(c * (d+1)) ∧
      c * (d+1) ≤ (3*c) * (m+2).log2 := by
  obtain ⟨c,h⟩ := counter_bits n a k
  refine ⟨c,fun m => ?_⟩
  let d := (LengthRegister.bits m).length
  have fit : m < 2^d := by
    simpa [LengthRegister.bits_value] using BinaryCounter.fits (LengthRegister.bits m)
  have lower : (m+2).log2 < d+2 := by
    apply (Nat.log2_lt (by omega : m+2 ≠ 0)).mpr
    rw [Nat.pow_succ,Nat.pow_succ]
    omega
  have pos : 1 ≤ (m+2).log2 := Nat.le_of_not_gt fun h => by
    have := (Nat.log2_lt (by omega : m+2 ≠ 0)).mp h
    omega
  have upper : d ≤ (m+2).log2 + 1 := LengthRegister.width_bound m
  constructor
  · exact Nat.lt_of_lt_of_le (h m) (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left c (show (m+2).log2 ≤ d+1 by omega)))
  · rw [Nat.mul_comm 3 c,Nat.mul_assoc]
    exact Nat.mul_le_mul_left c (show d+1 ≤ 3*(m+2).log2 by omega)

end ATL.Complexity.ClaimGame.Stream
