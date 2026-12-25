import ATL.Satisfiability.HintikkaVocabulary

/-! The state rule SR (GS09, Section 4.2). Minimize among all downward
saturated extensions before adding the optional seriality formula.
Contradiction elimination is a later rule. -/
namespace ATL.Hintikka
open Form
variable {A P S : Type}
abbrev SetOf (A P : Type) := Form A P → Prop
def Sub (D E : SetOf A P) := ∀ f, D f → E f

structure Minimal (D E : SetOf A P) : Prop where
  extendsSet : Sub D E
  saturated : Closed E
  least : ∀ F, Sub D F → Closed F → Sub F E → Sub E F

def HasNext (E : SetOf A P) := ∃ C f, E (next C f) ∨ E (neg (next C f))

def finish (p : P) (E : SetOf A P) : SetOf A P :=
  fun f => E f ∨ (¬ HasNext E ∧ f = serial p)

def SR (p : P) (D F : SetOf A P) :=
  ∃ E, Minimal D E ∧ F = finish p E

variable {D E F : SetOf A P}

theorem minimal_exists (d : Sub D E) (sat : Closed E)
    (l : Pool A P) (fin : ∀ f, E f → f ∈ l) :
    ∃ F, Minimal D F ∧ Sub F E := by
  classical
  induction eqn : l.length using Nat.strongRecOn generalizing E l with
  | ind n ih =>
    by_cases h : Minimal D E
    · exact ⟨E,h,fun _ e => e⟩
    have smaller : ∃ F, Sub D F ∧ Closed F ∧ Sub F E ∧ ¬ Sub E F := by
      apply Classical.byContradiction
      intro none
      exact h ⟨d,sat,fun F a b c => Classical.byContradiction fun k => none ⟨F,a,b,c,k⟩⟩
    obtain ⟨R,a,b,c,k⟩ := smaller
    let m := l.filter (fun f => decide (R f))
    have less : m.length < n := by
      apply Nat.lt_of_not_ge
      intro bad
      have eq : m = l := List.filter_sublist.eq_of_length_le (show l.length ≤ m.length by omega)
      exact k fun f e => of_decide_eq_true (List.mem_filter.mp
        (show f ∈ m by rw [eq]; exact fin f e)).2
    have cut : ∀ f, R f → f ∈ m :=
      fun f r => List.mem_filter.mpr ⟨fin _ (c f r),decide_eq_true r⟩
    obtain ⟨T,g,u⟩ := ih _ less a b m cut rfl
    exact ⟨T,g,fun f v => c f (u f v)⟩

theorem Minimal.within (h : Minimal D E) (en : Enough F) (incl : Sub D F) : Sub E F := by
  have a := h.least _ (fun f e => ⟨h.extendsSet f e,incl f e⟩)
    (restrict_closed h.saturated en) (fun _ g => g.1)
  exact fun f e => (a f e).2

theorem sr_bound {p : P} (h : SR p D E) (en : Enough F) (incl : Sub D F) (ser : F (serial p)) :
    Sub E F := by
  obtain ⟨R,a,rfl⟩ := h
  rintro f (b|⟨_,rfl⟩)
  · exact a.within en incl f b
  · exact ser

theorem sr_contains {p : P} (h : SR p D E) : Sub D E := by
  obtain ⟨R,a,rfl⟩ := h
  exact fun f b => .inl (a.extendsSet f b)

theorem sr_closed {p : P} (h : SR p D E) : Closed E := by
  obtain ⟨R,a,rfl⟩ := h
  have g := a.saturated
  constructor <;> unfold finish serial <;> intro <;> grind [Closed]

theorem sr_next {p : P} (h : SR p D E) : HasNext E := by
  obtain ⟨R,a,rfl⟩ := h
  by_cases b : HasNext R
  · obtain ⟨C,f,b⟩ := b
    exact ⟨C,f,b.imp Or.inl Or.inl⟩
  · exact ⟨_,_,.inl (.inr ⟨b,rfl⟩)⟩

theorem serial_true (M : Model A S P) (s : S) (p : P) : extended M s (serial p) := by
  rw [extended,serial,core,M.satisfies_next_iff_cpre]
  refine ⟨fun a _ => Classical.choice (M.actionNonempty s a),fun j _ => ?_⟩
  rw [top,core,M.satisfies_imp]
  exact id

theorem minimize_inside (l : Pool A P) (holds : Sub (· ∈ l) E) (g : Closed E) :
    ∃ R, Minimal (· ∈ l) R ∧ Sub R E := by
  let V := l.flatMap kit
  have incl (f) (m : f ∈ l) : f ∈ V := List.mem_flatMap.mpr ⟨f,m,(signs f).1⟩
  have en : closedList V := by
    intro f m g e
    obtain ⟨u,h,k⟩ := List.mem_flatMap.mp m
    exact List.mem_flatMap.mpr ⟨u,h,sufficient u f k g e⟩
  obtain ⟨R,a,b⟩ := minimal_exists (D := fun f => f ∈ l)
    (E := fun f => E f ∧ f ∈ V)
    (fun f m => ⟨holds f m,incl f m⟩) (restrict_closed g en) V
    (fun _ e => e.2)
  exact ⟨R,a,fun f e => (b f e).1⟩

/-- GS09 Lemma 5.1 for any finite prestate, on the very same model and point. -/
theorem sr_model (p : P) (M : Model A S P) (s : S) (l : Pool A P)
    (holds : ∀ f ∈ l, extended M s f) :
    ∃ F, SR p (fun f => f ∈ l) F ∧ Sub F (extended M s) := by
  obtain ⟨R,a,b⟩ := minimize_inside l (E := extended M s) holds (extended_closed M s)
  refine ⟨_,⟨R,a,rfl⟩,?_⟩
  rintro f (m|⟨_,rfl⟩)
  · exact b f m
  · exact serial_true M s p

end ATL.Hintikka
