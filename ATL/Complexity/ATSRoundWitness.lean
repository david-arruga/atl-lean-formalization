import ATL.Complexity.ATSPairSATRead
import ATL.Complexity.ATSSequential
import ATL.Complexity.ATSVerifierFamilyBounded

/-! A single oracle for all adaptive rounds. The width is recovered
from the self-delimiting original word in the request, not from its
padded history. A malformed leading field has no witnesses. -/
namespace ATL.Complexity.ATSRoundWitness
open Encoding ATSVerifier.Family

def Valid (k : Nat) (u z : Word) : Prop :=
  ∃ n v, readHeader u = some (n,v) ∧ n ≤ v.length ∧ z.length = (n+2)^k

theorem valid_header (k n : Nat) (u z : Word) :
    Valid k (putHeader n u) z ↔ n ≤ u.length ∧ z.length = (n+2)^k := by
  simp only [Valid,readHeader_putHeader,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,h⟩; exact h
  · exact fun h => ⟨_,_,⟨rfl,rfl⟩,h⟩

theorem valid_bound {k : Nat} {u z : Word} (h : Valid k u z) :
    z.length ≤ (u.length+2)^k := by
  obtain ⟨n,v,e,_,l⟩ := h
  rw [l,(readHeader_iff ..).mp e,putHeader_length]
  exact Nat.pow_le_pow_left (by omega) _

def language (V : Language) (k : Nat) : Language := fun r =>
  match ATSPairSAT.splitPair r with
  | none => False
  | some (u,z) => Valid k u z ∧ V (u ++ z)

theorem language_pair (V : Language) (k : Nat) (u z : Word) :
    language V k (pair u z) ↔ Valid k u z ∧ V (u ++ z) := by
  rw [language,ATSPairSAT.split_pair]

noncomputable def oracle (V : Language) (k : Nat) (u : Word) : Bool := by
  classical
  exact decide (∃ z : Word, Valid k u z ∧ V (u ++ z))

theorem oracle_iff (V : Language) (k : Nat) (u : Word) :
    oracle V k u = true ↔ ∃ z : Word, Valid k u z ∧ V (u ++ z) := by
  classical
  rw [oracle,decide_eq_true_iff]

theorem projection (V : Language) (k : Nat) (u : Word) :
    oracle V k u = true ↔ Bounded.projection (language V k) k u := by
  rw [oracle_iff,Bounded.projection]
  constructor
  · rintro ⟨z,h,t⟩
    exact ⟨z,valid_bound h,(language_pair ..).mpr ⟨h,t⟩⟩
  · rintro ⟨z,_,e⟩
    exact ⟨z,(language_pair ..).mp e⟩

theorem exact_query (V : Language) (s k : Nat) (w : Word)
    (a : Fin ((w.length+2)^s) → Bool) (r : Fin ((w.length+2)^s)) :
    oracle V k (ATSSequential.input w a r []) = true ↔
      ∃ z : Word, z.length = (w.length+2)^k ∧ V (ATSSequential.input w a r z) := by
  rw [oracle_iff]
  apply exists_congr
  intro z
  have e : ATSSequential.input w a r [] ++ z = ATSSequential.input w a r z := by
    simp [ATSSequential.input,List.append_assoc]
  rw [e]
  apply and_congr_left
  intro _
  rw [ATSSequential.input,ATSVerifier.prefix_pair,valid_header]
  simp

end ATL.Complexity.ATSRoundWitness
