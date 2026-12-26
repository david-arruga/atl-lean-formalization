import ATL.Complexity.ATSRecount

/-! The additional scans have quadratic cost even on arbitrary
names and duplicates. The original cubic envelope still holds on
every binary word, including malformed inputs. -/
namespace ATL.Complexity.ATSRecount
open Encoding ATSClauses ATSOnWords
variable (w : Word)

theorem dictionary_extra :
    (translate w).cost ≤ (Binary.translate w).cost + 9*(w.length+4)^2 := by
  rw [translate_cost]
  apply Nat.add_le_add_left
  split
  · exact dictionary_bound (by assumption)
  · exact Nat.zero_le _

theorem clock :
    (translate w).cost ≤ 65536*(w.length+4)^3+27*(w.length+4)^2+11*w.length+24 := by
  have := Binary.clock w
  have := dictionary_extra w
  omega

theorem cubic : (translate w).cost ≤ 65565*(w.length+4)^3 := by
  have := clock w
  have : 4*(w.length+4) ≤ (w.length+4)^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have s : 4*(w.length+4)^2 ≤ (w.length+4)^3 := by
    rw [Nat.pow_succ _ 2,Nat.mul_comm 4]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

theorem all_words :
    let t := translate w
    Promised t.out ∧ (Pre t.out ↔ Binary.Yes w) ∧ (Holds t.out ↔ Binary.Yes w) ∧
    t.out.length ≤ t.cost ∧ t.cost ≤ 65565*(w.length+4)^3 := by
  refine ⟨?_,?_,?_,(translate w).paid,cubic w⟩
  · rw [translate_out]
    exact (Binary.reduction w).1
  · rw [translate_out]
    exact Binary.pre w
  · rw [translate_out]
    exact Binary.holds w

end ATL.Complexity.ATSRecount
