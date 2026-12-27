import ATL.Complexity.ImplicitTimed

/-! MC-010. Fixed polynomial block lengths, one common ordinary
polynomial predicate. The header delimits the source. Its length
and the two fixed exponents determine both block boundaries. -/
namespace ATL.Complexity
open Encoding

def InSigma2P (L : Language) :=
  ∃ V s j, InP V ∧ ∀ w : Word, L w ↔
    ∃ x : Word, x.length = (w.length+2)^s ∧
      ∀ y : Word, y.length = (w.length+2)^j → V (ATSVerifier.prefixOf w ++ (x ++ y))

def InDelta3P (L : Language) : Prop :=
  ∃ O : Word → Bool, InSigma2P (fun q => O q = true) ∧
    ∃ n a d, ∃ T : ATSOracleTape.Table n a, ATSOracleTape.DecidesWithin T O L d

namespace Implicit.Projection
variable {L : Language}

theorem vector (p : Nat) (x : Word) (h : x.length = p) :
    ∃ a : Fin p → Bool, List.ofFn a = x := by
  subst p
  exact ⟨x.get,by apply List.ext_getElem <;> simp⟩

theorem characterization : InSigma2P L ↔ Class L := by
  constructor
  · rintro ⟨V,s,j,t,e⟩
    refine ⟨complement V,s,j,t.complement_closed,fun w => (e w).trans ?_⟩
    simp only [accepts,complement,Classical.not_not]
    constructor
    · rintro ⟨x,l,h⟩
      obtain ⟨a,rfl⟩ := vector _ x l
      exact ⟨a,h⟩
    · rintro ⟨a,h⟩
      exact ⟨List.ofFn a,List.length_ofFn,h⟩
  · rintro ⟨V,s,j,t,e⟩
    refine ⟨complement V,s,j,t.complement_closed,fun w => (e w).trans ?_⟩
    constructor
    · rintro ⟨a,h⟩
      exact ⟨List.ofFn a,List.length_ofFn,h⟩
    · rintro ⟨x,l,h⟩
      obtain ⟨a,rfl⟩ := vector _ x l
      exact ⟨a,h⟩

theorem physical (h : InSigma2P L) :
    ∃ f, HardWriter.Timed f ∧ ∀ w, (Wire.Pre (f w) ↔ L w) ∧ (Wire.Holds (f w) ↔ L w) :=
  hardness (characterization.mp h)

theorem preHard (h : InSigma2P L) : HardWriter.Reduces L Wire.Pre := by
  obtain ⟨f,t,r⟩ := physical h
  exact ⟨f,t,fun w => (r w).1⟩

end Implicit.Projection
end ATL.Complexity
