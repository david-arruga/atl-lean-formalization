import ATL.Satisfiability.ScheduledFulfillment

/-! Truth in the finite scheduled model and correctness of type elimination. -/
namespace ATL.TypeElimination.ScheduledModel
open InputFormula
variable {n p : Nat}

theorem truth (root x : InputFormula n p) (inside : x ∈ closure root) (s : State root) :
    labelled root x s ↔ (model root).Satisfies x.decode s := by
  classical
  induction x generalizing s with
  | atom a => rfl
  | neg a ih =>
    have child := closure_closed root _ inside a (by simp [obligations])
    have rule : labelled root a s ↔ ¬ labelled root (.neg a) s := (localType root s).rules _ inside
    change labelled root (.neg a) s ↔ ¬ (model root).Satisfies a.decode s
    rw [← ih child s]
    exact ⟨fun hn hp => (rule.mp hp) hn, fun hp => Classical.byContradiction (fun hn => hp (rule.mpr hn))⟩
  | disj a b iha ihb =>
    have rule := (localType root s).rules _ inside
    change labelled root (.disj a b) s ↔ labelled root a s ∨ labelled root b s at rule
    rw [iha (closure_closed root _ inside a (by simp [obligations])),
      ihb (closure_closed root _ inside b (by simp [obligations]))] at rule
    exact rule
  | next c a ih =>
    have child := closure_closed root _ inside a (by simp [obligations])
    have eq : labelled root a = (model root).Satisfies a.decode := funext fun z => propext (ih child z)
    have h := next_mem_iff (localType root s) (nextCompatible root s) c a inside
    change labelled root (.next c a) s ↔ (model root).cpre (members c) (labelled root a) s at h
    rw [eq] at h
    exact h.trans ((model root).satisfies_next_iff_cpre ..).symm
  | always c a ih =>
    have child := closure_closed root _ inside a (by simp [obligations])
    have eq : labelled root a = (model root).Satisfies a.decode := funext fun z => propext (ih child z)
    exact (labelled_always_iff root c a inside s).trans (by rw [eq]; exact Iff.rfl)
  | «until» c a b iha ihb =>
    have ea : labelled root a = (model root).Satisfies a.decode :=
      funext fun z => propext (iha (closure_closed root _ inside a (by simp [obligations])) z)
    have eb : labelled root b = (model root).Satisfies b.decode :=
      funext fun z => propext (ihb (closure_closed root _ inside b (by simp [obligations])) z)
    exact (labelled_until_iff root c a b inside s).trans (by rw [ea, eb]; exact Iff.rfl)

theorem survives_iff_satisfied (root : InputFormula n p) :
    (∃ row ∈ survivors root, root ∈ row) ↔ ∃ s : State root, (model root).Satisfies root.decode s := by
  constructor
  · rintro ⟨row, mem, hit⟩
    obtain ⟨ix, bound, eq⟩ := List.getElem_of_mem mem
    let s : State root := (⟨ix,bound⟩, ⟨0,period_pos root⟩)
    refine ⟨s, (truth root root (root_mem_closure root) s).mp ?_⟩
    change root ∈ (survivors root)[ix]
    rw [eq]
    exact hit
  · rintro ⟨s, yes⟩
    exact satisfied_has_survivor (model root) s root yes

/-- Acceptance by type elimination is equivalent to satisfiability in an
arbitrary CGS on the supplied finite agent and atom signatures. -/
theorem accepts_iff_satisfiable (root : InputFormula n p) :
    rejects root = false ↔ ∃ (S : Type) (M : Model (Fin n) S (Fin p)) (s : S), M.Satisfies root.decode s := by
  have accepted : rejects root = false ↔ ∃ row ∈ survivors root, root ∈ row := by
    simp [rejects, List.any_eq_true]
  rw [accepted]
  constructor
  · intro h
    obtain ⟨s, yes⟩ := (survives_iff_satisfied root).mp h
    exact ⟨State root, model root, s, yes⟩
  · rintro ⟨_, M, s, yes⟩
    exact satisfied_has_survivor M s root yes

end ATL.TypeElimination.ScheduledModel
