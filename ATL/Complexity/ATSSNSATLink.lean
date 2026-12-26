import ATL.Complexity.ATSSNSATLinkJoin

/-! A common local CNF may refer to a history through arbitrary
designated variables. No freshness or separation assumptions on
those variables are needed. Aliased slots impose all corresponding
equalities on the same variable. -/
namespace ATL.Complexity.ATSSNSAT.Link
open ATSClauses

variable {m p : Nat} (f : CNF.Form m) (slot : Bool → Fin p → Fin m)

/-- The original variables occupy the prefix of the CNF writer's
array of variable names. All extra controls address that prefix. -/
def game : ATSSNSAT.Instance (CNF.variables f) (CNF.count f+3*p) p :=
  join (CNF.writer f).out (fun b t => CNF.input (CNF.volume f) (slot b t))

theorem writer_all (v : Fin (CNF.variables f) → Bool) :
    (∀ j, CNF.Wins v ((CNF.writer f).out.clause j)) ↔
      CNF.All v (CNF.rows (CNF.volume f) 0 f) := by
  rw [CNF.writer_out]
  constructor
  · intro h c hc
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hc
    subst c
    let j : Fin (CNF.count f) := ⟨i.val,Nat.lt_of_lt_of_eq i.isLt (CNF.rows_length ..)⟩
    have u := h j
    simp only [CNF.translate,List.getElem_toArray,j] at u
    exact u
  · intro h j
    simp only [CNF.translate,List.getElem_toArray]
    exact h _ (List.getElem_mem _)

theorem local_iff (r : Fin p) (v : Fin (CNF.variables f) → Bool) (z : Fin p → Bool) :
    Satisfied (game f slot) r (Sum.elim v z) ↔
      CNF.All v (CNF.rows (CNF.volume f) 0 f) ∧
        ∀ t, pins slot r t (CNF.project v) z := by
  refine (join_iff (CNF.writer f).out (fun b t => CNF.input (CNF.volume f) (slot b t)) r v z).trans ?_
  exact and_congr (writer_all f v) Iff.rfl

theorem question_iff (r : Fin p) (z : Fin p → Bool) :
    Question (game f slot) r z ↔
      ∃ v, CNF.Holds f v ∧ ∀ t : Fin p,
        v (slot false t) = decide (t.val < r.val) ∧
        v (slot true t) = (if t.val < r.val then z t else false) := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨ok,e⟩ := (local_iff ..).mp h
    exact ⟨CNF.project v,(CNF.projection ..).mpr ⟨v,rfl,ok⟩,e⟩
  · rintro ⟨u,h,e⟩
    obtain ⟨v,rfl,ok⟩ := (CNF.projection ..).mp h
    exact ⟨v,(local_iff ..).mpr ⟨ok,e⟩⟩

theorem answer_iff (r : Fin p) :
    answer (game f slot) r = true ↔
      ∃ v, CNF.Holds f v ∧ ∀ t : Fin p,
        v (slot false t) = decide (t.val < r.val) ∧
        v (slot true t) = (if t.val < r.val then answer (game f slot) t else false) :=
  (solves _ r).trans (question_iff ..)

end ATL.Complexity.ATSSNSAT.Link
