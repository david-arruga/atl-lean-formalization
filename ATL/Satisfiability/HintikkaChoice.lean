import ATL.Satisfiability.HintikkaState

/-! When can a true beta choice be retained by inclusion minimization?
No change to the SR rule is made. The test is before serial padding. -/
namespace ATL.Hintikka
variable {A P S : Type} {D E : SetOf A P}

/-- For a closed extension E of D, every closed intermediate extension
has to retain the requested formula. -/
def Required (D E : SetOf A P) (t : Form A P) :=
  ∀ R, Sub D R → Closed R → Sub R E → R t

theorem minimal_choice (l : Pool A P) (M : Model A S P) (s : S) (t : Form A P) :
    let D : SetOf A P := (· ∈ l)
    (∃ R, Minimal D R ∧ Sub R (extended M s) ∧ R t) ↔
    ∃ E, Sub D E ∧ Closed E ∧ Sub E (extended M s) ∧ Required D E t := by
  intro D
  constructor
  · rintro ⟨R,m,b,h⟩
    exact ⟨R,m.extendsSet,m.saturated,b,fun F a g c => m.least F a g c t h⟩
  · rintro ⟨R,a,g,b,h⟩
    obtain ⟨F,z,sub⟩ := minimize_inside l a g
    exact ⟨F,z,fun f r => b _ (sub f r),h F z.extendsSet z.saturated sub⟩

/-- A closed extension already forced by the prestate precludes adding
any absent target merely because it holds in the chosen model. -/
theorem rigid_choice (a : Sub D E) (g : Closed E)
    (forced : ∀ F, Sub D F → Closed F → Sub E F) (t : Form A P) (absent : ¬ E t) :
    ¬ ∃ R, Minimal D R ∧ R t := by
  rintro ⟨R,m,h⟩
  exact absent (m.least E a g (forced R m.extendsSet m.saturated) t h)

end ATL.Hintikka
