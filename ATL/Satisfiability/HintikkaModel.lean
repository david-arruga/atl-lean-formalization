import ATL.Satisfiability.Hintikka

/-! GS09 Theorem 3.5. Every formula true at a state enters its extended
label. The counterstrategy for a failure of safety reacts to the actual
proposal, and is not a strategy of the complementary coalition. -/
namespace ATL.Hintikka
variable {A P S : Type} (M : Model A S P) (s : S)

theorem extended_conj (f g : Form A P) :
    extended M s (conj f g) ↔ extended M s f ∧ extended M s g := by
  simp only [extended,conj,core,Model.satisfies_imp,Model.Satisfies]
  grind

theorem extended_grand (f : Form A P) :
    extended M s (.neg (.next (fun _ => True) f)) →
      extended M s (.next (fun _ => False) (.neg f)) := by
  change (¬ M.Satisfies (.next (fun _ => True) (core f)) s) →
    M.Satisfies (.next (fun _ => False) (.neg (core f))) s
  rw [M.satisfies_next_iff_cpre,M.satisfies_next_iff_cpre,
    M.cpre_all_iff_not_empty_compl,Classical.not_not]
  exact id

theorem extended_always (C : A → Prop) (f : Form A P) :
    extended M s (.always C f) ↔
      extended M s f ∧ extended M s (.next C (.always C f)) := by
  simp only [extended,core,M.satisfies_next_iff_cpre]
  exact M.safe_unfold C (M.Satisfies (core f)) s

theorem extended_until (C : A → Prop) (f g : Form A P) :
    extended M s (.until C f g) ↔
      extended M s g ∨ (extended M s f ∧ extended M s (.next C (.until C f g))) := by
  simp only [extended,core,M.satisfies_next_iff_cpre]
  exact M.reachUntil_unfold C (M.Satisfies (core f)) (M.Satisfies (core g)) s

theorem extended_closed : Closed (extended M s) where
  double _ := Classical.byContradiction
  refute f g := by simp only [extended,core,Model.Satisfies,Model.satisfies_imp]; grind
  grand := extended_grand M s
  persist C f := (extended_always M s C f).mp
  imply f g := by simp only [extended,core,Model.Satisfies,Model.satisfies_imp]; grind
  progress C f g := by
    rw [extended_conj]
    exact (extended_until M s C f g).mp
  block C f g := by
    rw [extended_conj,extended_conj]
    change (¬ extended M s (.until C f g)) →
      (¬ extended M s g ∧ ¬ extended M s f) ∨
      (¬ extended M s g ∧ ¬ extended M s (.next C (.until C f g)))
    rw [extended_until]
    grind
  fail C f := by
    change (¬ extended M s (.always C f)) →
      (¬ extended M s f) ∨ ¬ extended M s (.next C (.always C f))
    rw [extended_always]
    grind

theorem of_model : Structure M.toGame (extended M) where
  consistent _ _ h := h
  closed := extended_closed M
  next s C f := (M.satisfies_next_iff_cpre C (core f) s).mp
  counter s C f := (M.not_satisfies_next_iff_completion C (core f) s).mp
  fulfil _ _ _ _ h := h
  failure s C f := (M.not_satisfies_always_iff_completion C (core f) s).mp

theorem witness_of_model {f : Form A P} (h : M.Satisfies (core f) s) :
    Witness M.toGame (extended M) f :=
  ⟨of_model M,s,h⟩

end ATL.Hintikka
