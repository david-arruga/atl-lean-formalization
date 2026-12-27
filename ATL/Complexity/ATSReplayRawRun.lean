import ATL.Complexity.ATSReplayRawHeader

/-! Total stack execution for raw packets. The polynomial bound
includes failed headers, incomplete masks and masks with no absent
position. It counts stack instructions, before one-tape simulation. -/
namespace ATL.Complexity.ATSOracleTape.Raw
open Encoding ATSStack

def exponent (d : Nat) := d+6
def bound (d N : Nat) := (N+2)^(exponent d)

theorem power_le (d N : Nat) :
    3*N+7+15*(N+2)^(d+1) ≤ bound d N := by
  have a : N+2 ≤ (N+2)^(d+1) := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show N+2 > 0 by omega)
      (show 1 ≤ d+1 by omega)
  have b := Nat.mul_le_mul_left ((N+2)^(d+1))
    (Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) 5)
  rw [bound,exponent,show d+6=d+1+5 by omega,Nat.pow_add (N+2) (d+1) 5]
  omega

theorem decoded (d : Nat) (u : Word) :
    Done ((program d).initial u) (bound d u.length) (read (d+1) u) := by
  have h := power_le d u.length
  simp only [read,bind]
  cases e : readHeader u with
  | none => exact (header_none d u 0 e).step (boot d u) (by omega)
  | some x =>
    obtain ⟨n,v⟩ := x
    have hu := (readHeader_iff ..).mp e
    have l : n ≤ u.length := by rw [hu,putHeader_length]; omega
    have m := Nat.pow_le_pow_left (Nat.add_le_add_right l 2) (d+1)
    have p := header_path d 0 n v
    rw [← hu,Nat.zero_add] at p
    exact (payload_done d n v).before ((Program.Path.step (boot d u)).trans p) (by omega)

theorem runs (d : Nat) (u : Word) :
    ∃ t ≤ bound d u.length,
      match read (d+1) u with
      | none => (program d).observe u t = some false
      | some x => (program d).observe u t = some true ∧
          ((program d).run u t).stacks .word = x.word ∧
          ((program d).run u t).stacks .prior = x.prior ∧
          ((program d).run u t).stacks .cert = x.cert ∧
          ((program d).run u t).stacks .fuel = List.replicate ((x.word.length+2)^d) true := by
  obtain ⟨y,⟨t,l,p⟩,h⟩ := decoded d u
  rw [Program.runFrom_initial] at p
  subst y
  refine ⟨t,l,?_⟩
  cases e : read (d+1) u <;> rw [e] at h <;> exact h

end ATL.Complexity.ATSOracleTape.Raw
