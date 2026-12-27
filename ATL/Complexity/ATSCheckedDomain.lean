import ATL.Complexity.ATSCheckedInvalid

/-! Total NP languages with a single bounded witness. A malformed
input has the empty witness for illegality, never for parsed invalidity. -/
namespace ATL.Complexity.ATSPromise
open Encoding Listed ATSRetained.Family ATSVerifier.Family

def bothWords := pairs (Prod.fst (α:=Word) (β:=Word)) Prod.snd

theorem pairSize : Num bothWords bothWords.size := by
  have a : Emit bothWords Prod.fst := input bothWords (some false)
  have b : Emit bothWords Prod.snd := input bothWords (some true)
  change Num bothWords (fun x => (pair x.1 x.2).length)
  simp only [pair,putHeader_length,List.length_append]
  exact plus (plus (size a) (constant _ 1)) (plus (size a) (size b))

theorem totalProjection {p : Word → Word → Prop} (h : Test bothWords (fun x => p x.1 x.2)) :
    InNP (fun w => ∃ z : Word, z.length ≤ (w.length+2)^1 ∧ p w z) := by
  obtain ⟨b,t,s⟩ := h
  obtain ⟨V,d,e⟩ := extension Prod.fst Prod.snd t
  refine ⟨V,1,d,fun w => ?_⟩
  unfold Bounded.projection
  apply exists_congr
  intro z
  exact and_congr_right (fun _ => ((e (w,z)).trans (s (w,z))).symm)

theorem failed : Test bothWords (fun x => fails x.1 x.2) :=
  failureTest pairSize (input bothWords (some false)) (input bothWords (some true))

theorem invalidNP : InNP InvalidCode := by
  have e : InvalidCode = (fun w => ∃ z : Word, z.length ≤ (w.length+2)^1 ∧ fails w z) := by
    funext w
    apply propext
    constructor
    · intro h
      obtain ⟨z,l,b⟩ := (failures w).mp h
      exact ⟨z,by rw [Nat.pow_one]; omega,b⟩
    · rintro ⟨z,_,s,d,i,b⟩
      exact ⟨s,d,fun h => Invalid.unsoundRow _ _ b (h i)⟩
  rw [e]
  exact totalProjection (p:=fails) failed

theorem illegalNP : InNP (fun w => ¬ ATSSNSAT.Input.Legal w) := by
  have a : Test bothWords (fun x => Parsed x.1) :=
    Test.bit (Checked.parsedBit (input bothWords (some false)))
  have e : (fun w => ¬ ATSSNSAT.Input.Legal w) =
      (fun w => ∃ z : Word, z.length ≤ (w.length+2)^1 ∧ (¬ Parsed w ∨ fails w z)) := by
    funext w
    apply propext
    rw [illegal]
    constructor
    · rintro (g|h)
      · exact ⟨[],Nat.zero_le _,.inl g⟩
      · obtain ⟨z,l,b⟩ := (failures w).mp h
        exact ⟨z,by rw [Nat.pow_one]; omega,.inr b⟩
    · rintro ⟨z,_,g|⟨s,d,i,b⟩⟩
      · exact .inl g
      · exact .inr ⟨s,d,fun h => Invalid.unsoundRow _ _ b (h i)⟩
  rw [e]
  exact totalProjection (p:=fun w z => ¬ Parsed w ∨ fails w z) (a.neg.either failed)

end ATL.Complexity.ATSPromise
