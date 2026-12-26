import ATL.Complexity.ATSSATWitness

/-! An exact-length binary witness verifier for the source language,
including the empty conjunction and all malformed inputs. No assumption
about the length of a supplied certificate in the soundness direction. -/
namespace ATL.Complexity.ATSSAT
open Encoding Guarded ATSClauses

theorem sound (w z : Word) (h : (check w z).out = true) : Binary.Yes w := by
  rw [Binary.yes_iff]
  dsimp only [check] at h
  split at h
  · contradiction
  · rename_i e; exact ⟨[],e,Binary.sat_nil⟩
  · rename_i c f e
    exact ⟨_,e,(Binary.pack_sat (c :: f) (Nat.succ_pos _)).mp
      ⟨assignment _ z.toArray,(test_iff _ _).mp h⟩⟩

theorem complete (w : Word) (h : Binary.Yes w) :
    ∃ z : Word, z.length = w.length ∧ (check w z).out = true := by
  obtain ⟨f,e,k⟩ := (Binary.yes_iff w).mp h
  dsimp only [check]
  rw [e]
  cases f with
  | nil => exact ⟨w,rfl,rfl⟩
  | cons c f =>
    have a := (Binary.dimensions e).1
    obtain ⟨v,hv⟩ := (Binary.pack_sat (c :: f) (Nat.succ_pos _)).mpr k
    obtain ⟨z,l,r⟩ := realizes v w.length (by omega)
    refine ⟨z,l,?_⟩
    dsimp only [instanceCheck]
    rw [r,test_iff]
    exact hv

theorem cost (w z : Word) : (check w z).cost ≤ 130*(w.length+4)^2+8*z.length := by
  have a := Binary.parse_cost w
  have b : w.length+4 ≤ (w.length+4)^2 := Nat.le_self_pow (by decide) _
  dsimp only [check]
  split
  · dsimp only; omega
  · dsimp only; omega
  · rename_i c f e
    have d := (Binary.dimensions e).1
    have v := Binary.packed_cost (f := c :: f) (Nat.succ_pos _) e
    have t : 12*(Binary.names (c :: f)).length*(c :: f).length ≤ 12*(w.length+4)^2 := by
      rw [Nat.mul_assoc,Nat.pow_two]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    dsimp only [instanceCheck]
    omega

theorem verifier (w : Word) :
    Binary.Yes w ↔ ∃ z : Word, z.length = w.length ∧ (check w z).out = true ∧
      (check w z).cost ≤ 138*(w.length+4)^2 := by
  constructor
  · intro h
    obtain ⟨z,l,r⟩ := complete w h
    have a := cost w z
    have b : w.length+4 ≤ (w.length+4)^2 := Nat.le_self_pow (by decide) _
    exact ⟨z,l,r,by omega⟩
  · rintro ⟨z,_,e,_⟩
    exact sound w z e

end ATL.Complexity.ATSSAT
