import ATL.Satisfiability.HintikkaPrepare

/-! No new eventuality escapes the test. The additional outer G is
only propagated positively. It does not recursively test its own body. -/
namespace ATL.Hintikka.Tableau.Prepare
open Form Board
variable {n : Nat} {P : Type} {p : P} {f : F n P}

def covered (l : Fs n P) (a : F n P) := ∀ b ∈ pivots a, b ∈ l

theorem cover_test (p : P) (l : Fs n P) (h : ∀ a ∈ l, covered (pivots f) a) :
    covered (pivots f) (test p l) := by
  induction l with
  | nil => simp [covered,test,top,pivots]
  | cons a l ih =>
    have b := h a List.mem_cons_self
    have d := ih (fun x m => h x (.tail _ m))
    simp only [covered,test,conj,pivots,List.mem_append] at b d ⊢
    grind

theorem nested (a : F n P) : ∀ b ∈ pivots a, covered (pivots a) b := by
  unfold covered
  induction a <;> simp only [pivots,List.mem_append,List.mem_cons,List.not_mem_nil] <;> grind

theorem cover_needs (l : Fs n P) : Enough (covered l) := by
  intro a h b m
  cases a
  case' neg a => cases a
  all_goals
    simp only [needs,negative,List.mem_cons,List.not_mem_nil,or_false] at m <;>
      first | contradiction | (rcases m with rfl|rfl|rfl) | (rcases m with rfl|rfl) | subst b
    all_goals simp only [covered,pivots,conj,dual,List.mem_append,List.mem_cons] at h ⊢
    all_goals grind

def margin (p : P) (f : F n P) (a : F n P) :=
  covered (pivots f) a ∨ a = input p f ∨ a = neg (neg (guard p f)) ∨
    a = guard p f ∨ a = next (fun _ => False) (guard p f)

theorem margin_enough (p : P) (f : F n P) : Enough (margin p f) := by
  rintro a (h|rfl|rfl|rfl|rfl) b m
  · exact Or.inl (cover_needs _ _ h _ m)
  · simp [input,conj,needs,negative] at m
    rcases m with rfl|rfl
    · exact Or.inl fun _ h => h
    · exact Or.inr (.inr (.inl rfl))
  · simp [needs,negative] at m
    exact Or.inr (.inr (.inr (.inl m)))
  · simp only [guard,needs,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact Or.inl (cover_test _ _ (nested f))
    · exact Or.inr (.inr (.inr (.inr rfl)))
  · simp [needs] at m
    exact Or.inr (.inr (.inr (.inl m)))

theorem margin_bound {D : Label n P} (d : Generated (input p f) p D) :
    Sub D (margin p f) := by
  have ser : margin p f (serial p) := Or.inl (by simp [covered,serial,top,pivots])
  induction d with
  | initial a => exact sr_bound a (margin_enough p f) (fun _ h => .inr (.inl h)) ser
  | step _ _ o v a ih =>
    exact sr_bound a (margin_enough p f) (o.pre_bound (margin_enough p f) ih ser v) ser

theorem carries {D : Label n P} (d : Generated (input p f) p D) : D (guard p f) := by
  induction d with
  | initial a => exact ((sr_closed a).unpack (sr_contains a _ rfl)).2
  | @step D E g _ o v a ih =>
    have c : Closed D := by cases g with
      | initial h | step _ _ _ _ h => exact sr_closed h
    obtain ⟨i,k⟩ := List.mem_iff_get.mp
      ((o.positive (fun _ => False,guard p f)).mpr (c.persist _ _ ih).2)
    refine sr_contains a _ (.inl (.inl ⟨i,?_,by unfold Order.goal; rw [k]⟩))
    intro x h
    unfold Order.owner at h
    rw [k] at h
    exact False.elim h

theorem target_decided {D : Label n P} (d : Generated (input p f) p D)
    (e : Event n P) (occ : D e.formula) : D e.target ∨ (∀ {S : Type} (M : Model (Fin n) S P) (s : S), Sub D (extended M s) → ¬ extended M s e.target) := by
  have c : Closed D := by cases d with
    | initial h | step _ _ _ _ h => exact sr_closed h
  have h := decides c p _ (c.persist _ _ (carries d)).1
  have a : covered (pivots f) e.formula := by
    rcases margin_bound d _ occ with m|m|m|m|m
    · exact m
    all_goals cases e <;> simp [Event.formula,input,conj,guard] at m
  cases e with
  | reach C x y =>
    rcases h y (a y (by simp [Event.formula,pivots])) with b|b
    · exact Or.inr fun _ _ sub => sub _ b
    · exact Or.inl b
  | fail C x =>
    rcases h x (a x (by simp [Event.formula,pivots])) with b|b
    · exact Or.inl b
    · exact Or.inr fun _ _ sub k => k (sub _ b)

end ATL.Hintikka.Tableau.Prepare
