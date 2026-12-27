import ATL.Complexity.ATSFlagTargets
import ATL.Complexity.ATSFlagScanLength

/-! The stream length is bounded directly from the actual verifier
dimensions. No flag producer or successful certificate is assumed. -/
namespace ATL.Complexity.ATSRetained
open Encoding ATSFlagScan ATSPrintDimensions

theorem flagSize {B N p r d : Nat} (pos : 1 ≤ B) (size : N ≤ B)
    (labels : p ≤ 2) (vars : r ≤ B) (acts : d ≤ B) :
    footprint N p r d ≤ 32*B^3 := by
  have one : 1 ≤ B^2 := Nat.one_le_pow _ _ pos
  have a : d*(2*N+2) ≤ 4*B^2 := times (i:=1) acts (by rw [Nat.pow_one]; omega)
  have b : r*(menuSize N 2+1) ≤ 10*B^2 :=
    times (i:=1) vars (by unfold menuSize; rw [Nat.pow_one]; omega)
  have c : lineSize N p r d+1 ≤ 31*B^2 := by
    unfold lineSize
    unfold menuSize at *
    omega
  have u : N*(lineSize N p r d+1) ≤ 31*B^3 := times (i:=2) size c
  have := Nat.one_le_pow 3 B pos
  unfold footprint
  omega

theorem flagPower {N D u : Nat} (h : u ≤ 32*((N+2)^D)^3) :
    u ≤ (N+2)^(D*3+5) := by
  rw [Nat.pow_add (N+2) (D*3) 5,Nat.pow_mul (N+2) D]
  rw [Nat.mul_comm 32] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) 5))

variable {n a : Nat} (M : Machine n a)

theorem oneFlags_length (k d : Nat) (w : Word) :
    let j := ATSVerifier.Family.exponent k d
    (bits (oneRowsOfFlags M k d w)).length ≤ (w.length+2)^(degree n a j*3+5) := by
  dsimp only [oneRowsOfFlags]
  rw [clause_length]
  have h := ATSPrintDimensions.bounded M k d w
  exact flagPower (flagSize (Nat.pow_pos (by omega)) h.q (by decide) h.m h.n)

theorem seqFlags_length (s k d : Nat) (w : Word) :
    let j := ATSSequential.exponent s k d
    (bits (seqRowsOfFlags M s k d w)).length ≤ (w.length+2)^(degree n a j*3+5) := by
  dsimp only [seqRowsOfFlags]
  rw [sequential_length]
  have h := ATSPrintDimensions.sequential M s k d w
  have z := h.total
  exact flagPower (flagSize (Nat.pow_pos (by omega)) h.q (by decide) (by omega) (by omega))

end ATL.Complexity.ATSRetained
