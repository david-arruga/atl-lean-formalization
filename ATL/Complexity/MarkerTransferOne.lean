import ATL.Complexity.MarkerDecision

/-! The serial widening writer preserves the one-letter restriction and rejects all other signatures. Both languages reject malformed inputs. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

namespace Single
open SerialMaps

theorem onSerial (k : Nat) (pos : 0 < k) (f : F p) (h : Small f) :
    language k (wide k f) ↔ p = 1 ∧ CTL.FiniteSatisfiable f := by
  have a : SATInput.language (wide k f) ↔ CTL.FiniteSatisfiable f := by
    have e := SerialMaps.fixed pos (SerialHardness.code f)
    rw [canonical_map _ _ h,SerialHardness.canonical f h,FixedReject.guard] at e
    exact (and_iff_right (show FixedReject.Matches k (wide k f) from
      (FixedReject.header _ _).mpr rfl)).symm.trans e
  rw [language,a,wide,headers]
  simp

theorem one_iff (f : F p) (h : Small f) :
    one (SerialHardness.code f) ↔ p = 1 ∧ CTL.FiniteSatisfiable f := by
  constructor
  · intro a
    obtain ⟨g,b,e,t⟩ := a
    have d := congrArg decodeFormula e
    rw [SerialHardness.code,SerialHardness.code,decodeFormula_encode,decodeFormula_encode] at d
    exact ⟨congrArg FormulaInput.atoms (Option.some.inj d),
      (SerialHardness.canonical f h).mp ⟨_,g,b,e,t⟩⟩
  · rintro ⟨rfl,a⟩
    exact ⟨f,h,rfl,a⟩

theorem transferOne {k : Nat} (pos : 0 < k) (w : Word) :
    language k (translate (wide k) w) ↔ one w := by
  by_cases a : Serial.Good w
  · obtain ⟨p,f,h,rfl⟩ := Serial.good_iff.mp a
    rw [canonical_map _ _ h,onSerial _ pos f h,one_iff f h]
  · rw [Serial.invalid _ a]
    exact iff_of_false (fun ⟨⟨v,e⟩,_⟩ => by cases k <;> contradiction)
      (fun ⟨f,b,e,_⟩ => a (Serial.good_iff.mpr ⟨_,f,b,e⟩))

theorem reduction {k : Nat} (pos : 0 < k) : HardWriter.Reduces one (language k) :=
  ⟨_,Serial.wide_timed k,transferOne pos⟩

end Single

end ATL.Complexity.Marker
