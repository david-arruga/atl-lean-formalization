import ATL.Satisfiability.HintikkaPrepared

/-! The tree encoding can repeat long operands. For the set of labels
we need only a constant number of additional entries per pivot. -/
namespace ATL.Hintikka.Tableau.Prepare
open Form Board
variable {n : Nat} {P : Type} {p : P} {f : F n P}

theorem pivot_pair (f : F n P) :
    ∀ a ∈ pivots f, a ∈ kit f ∧ neg a ∈ kit f := by
  induction f with
  | atom a => simp [pivots]
  | neg a ih | next C a ih =>
    rw [pivots,kit]
    intro b m
    exact ⟨List.mem_append_right _ (ih b m).1,List.mem_append_right _ (ih b m).2⟩
  | imp a b ha hb =>
    simp only [pivots,kit,List.mem_append]
    grind
  | always C a ih =>
    have := signs a
    simp only [pivots,kit,List.mem_append,List.mem_cons]
    grind
  | «until» C a b ha hb =>
    have := signs b
    simp only [pivots,kit,List.mem_append,List.mem_cons]
    grind

def extra (p : P) : Fs n P → Fs n P
  | [] => []
  | a :: l => [test p (a :: l),imp a a,neg (neg (test p l))] ++ extra p l

theorem extra_length (p : P) (l : Fs n P) : (extra p l).length = 3*l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [extra,ih]; omega

def compact (p : P) (f : F n P) : Fs n P :=
  [input p f,neg (neg (guard p f)),guard p f,next (fun _ => False) (guard p f)] ++
    (extra p (pivots f) ++ vocabulary f p)

theorem compact_length (p : P) (f : F n P) :
    (compact p f).length ≤ 14 * size f + 13 := by
  have := bound_length f p
  have := pivot_count f
  simp only [compact,List.length_append,extra_length,List.length_cons,List.length_nil]
  omega

theorem test_mem (p : P) (f : F n P) (l : Fs n P) :
    test p l ∈ extra p l ++ vocabulary f p := by
  cases l with
  | nil =>
    apply List.mem_append_right
    apply List.mem_append_right
    rw [serial,kit]
    exact List.mem_append_right _ (signs _).1
  | cons a l => exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)

theorem extra_closed (p : P) (f : F n P) (l : Fs n P) (sub : l ⊆ pivots f) :
    closedList (extra p l ++ vocabulary f p) := by
  induction l with
  | nil => exact enough f p
  | cons a l ih =>
    have smaller := ih (fun _ m => sub (.tail _ m))
    have pair := pivot_pair f a (sub List.mem_cons_self)
    rw [extra,List.append_assoc]
    intro x m y d
    rcases List.mem_append.mp m with h|h
    · apply List.mem_append.mpr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · simp [test,conj,needs,negative] at d
        exact .inl (by simp [d])
      · simp [needs] at d
        exact .inr (List.mem_append_right _ (List.mem_append_left _ (by grind)))
      · simp [needs,negative] at d
        exact .inr (d.symm ▸ test_mem p f l)
    · exact List.mem_append_right _ (smaller _ h _ d)

theorem compact_enough (p : P) (f : F n P) : closedList (compact p f) := by
  intro x m y d
  rcases List.mem_append.mp m with h|h
  · apply List.mem_append.mpr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · simp [input,conj,needs,negative] at d
      rcases d with rfl|rfl
      · exact .inr (List.mem_append_right _ (List.mem_append_left _ (signs _).1))
      · exact .inl (by simp)
    · simp [needs,negative] at d
      exact .inl (by simp [d])
    · simp only [guard,needs,List.mem_cons,List.not_mem_nil,or_false] at d
      rcases d with rfl|rfl
      · exact .inr (test_mem p f _)
      · exact .inl (by simp [guard])
    · simp [needs] at d
      exact .inl (by simp [d])
  · exact List.mem_append_right _ (extra_closed p f _ (fun _ h => h) x h y d)

theorem compact_bound {D : Label n P} (d : Generated (input p f) p D) :
    Sub D (· ∈ compact p f) := by
  have ser : serial p ∈ compact p f :=
    List.mem_append_right _ (List.mem_append_right _ (serial_allowed f p))
  induction d with
  | initial a =>
    exact sr_bound a (compact_enough p f)
      (by rintro _ rfl; exact List.mem_append_left _ List.mem_cons_self) ser
  | step _ _ o v a ih =>
    exact sr_bound a (compact_enough p f) (o.pre_bound (compact_enough p f) ih ser v) ser

end ATL.Hintikka.Tableau.Prepare
