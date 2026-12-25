import ATL.Satisfiability.HintikkaModel

/-! GS09 Theorem 3.9. Only one-sided truth is needed for partial labels.
Positive G is an invariant. Negative U is a postfixed point of the dual
predecessor with a target exclusion even at a guard failure. -/
namespace ATL.Hintikka
variable {A P S : Type} {G : Game A S} {L : Labels A S P}

def Supported (G : Game A S) (L : Labels A S P) (f : Form A P) :=
  ∀ s, (L s f → (expand G L).Satisfies (core f) s) ∧
    (L s (.neg f) → ¬ (expand G L).Satisfies (core f) s)

variable (H : Structure G L)
include H

theorem always_invariant {f : Form A P} (ih : Supported G L f) (C : A → Prop) :
    ∀ s, L s (.always C f) → (expand G L).Satisfies (core (.always C f)) s := by
  apply G.safe_of_invariant C ((expand G L).Satisfies (core f)) (fun s => L s (.always C f))
  intro s h
  obtain ⟨now,later⟩ := (H.closed s).persist _ _ h
  exact ⟨(ih s).1 now,H.next _ _ _ later⟩

theorem until_exclusion {f g : Form A P} (ih : Supported G L f) (jh : Supported G L g)
    (C : A → Prop) : ∀ s, L s (.neg (.until C f g)) →
      ¬ (expand G L).Satisfies (core (.until C f g)) s := by
  let M := expand G L
  let I := fun s => L s (.neg (.until C f g))
  apply (G.not_reachUntil_greatest C (M.Satisfies (core f)) (M.Satisfies (core g))).2 I
  intro s h
  rcases (H.closed s).block C f g h with a | b
  · obtain ⟨miss,stop⟩ := (H.closed s).unpack a
    exact ⟨(jh s).2 miss,.inl ((ih s).2 stop)⟩
  · obtain ⟨miss,step⟩ := (H.closed s).unpack b
    obtain ⟨c,reply⟩ := H.counter _ _ _ step
    exact ⟨(jh s).2 miss,.inr ⟨G.projectMove C s c,reply⟩⟩

theorem truth (f : Form A P) : Supported G L f := by
  let M := expand G L
  induction f with
  | atom a => exact fun s => ⟨id,H.consistent s _⟩
  | neg f ih =>
    intro s
    exact ⟨(ih s).2,fun h n => n ((ih s).1 ((H.closed s).double f h))⟩
  | imp f g ih jh =>
    intro s
    simp only [core,Model.satisfies_imp]
    constructor
    · intro h a
      rcases (H.closed s).imply _ _ h with n | b
      · exact absurd a ((ih s).2 n)
      · exact (jh s).1 b
    · intro h a
      obtain ⟨yes,no⟩ := (H.closed s).refute _ _ h
      exact (jh s).2 no (a ((ih s).1 yes))
  | next C f ih =>
    intro s
    constructor
    · intro h
      apply (M.satisfies_next_iff_cpre C (core f) s).mpr
      exact G.cpre_mono C (fun t => (ih t).1) (H.next s C f h)
    · intro h
      obtain ⟨c,reply⟩ := H.counter s C f h
      exact (M.not_satisfies_next_iff_completion C (core f) s).mpr
        ⟨c,fun m => (ih _).2 (reply m)⟩
  | always C f ih =>
    intro s
    refine ⟨always_invariant H ih C s,fun h => ?_⟩
    obtain ⟨R,win⟩ := H.failure _ _ _ h
    apply (M.not_satisfies_always_iff_completion C (core f) s).mpr
    refine ⟨R,fun u play => ?_⟩
    obtain ⟨i,miss⟩ := win u play
    exact ⟨i,(ih _).2 miss⟩
  | «until» C f g ih jh =>
    intro s
    refine ⟨fun h => ?_,until_exclusion H ih jh C s⟩
    obtain ⟨F,win⟩ := H.fulfil _ _ _ _ h
    refine ⟨F,fun u play => ?_⟩
    obtain ⟨i,hit,before⟩ := win u play
    exact ⟨i,(jh _).1 hit,fun j lt => (ih _).1 (before j lt)⟩

omit H in
theorem model_of_witness {f : Form A P} (h : Witness G L f) :
    ∃ s, (expand G L).Satisfies (core f) s := by
  obtain ⟨a,s,b⟩ := h
  exact ⟨s,(truth a f s).1 b⟩

omit H in
theorem on_frame (G : Game A S) (f : Formula A P) (s : S) :
    (∃ V : S → P → Prop, (Model.mk G V).Satisfies f s) ↔
      ∃ L : Labels A S P, Structure G L ∧ L s (source f) := by
  constructor
  · rintro ⟨V,h⟩
    let M := Model.mk G V
    exact ⟨extended M,of_model M,by unfold extended; rwa [roundtrip]⟩
  · rintro ⟨D,a,h⟩
    have z := (truth a (source f) s).1 h
    rw [roundtrip] at z
    exact ⟨_,z⟩

end ATL.Hintikka
