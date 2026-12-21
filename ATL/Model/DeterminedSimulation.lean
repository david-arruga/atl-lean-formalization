import ATL.Model.ComplementMatching

namespace ATL.Model
variable {Agent Atom S T : Type}
variable (M : Model Agent S Atom) (N : Model Agent T Atom)
variable (A : Agent → Prop)

/-- No finiteness is needed for preservation. In particular there is
no hypothesis on the target beyond the standard game axioms. -/
theorem determined_transfer {R : S → T → Prop} (sim : M.SimulationFor N (· = A) R)
    (det : ∀ ⦃s t⦄, R s t → M.DeterminedAt A s) {s t} (h : R s t) :
    ∀ f, Formula.SupportedBy (· = A) (· = (fun a => ¬ A a)) f →
      M.Satisfies f s → N.Satisfies f t := by
  intro f ok
  apply ok.transfer sim.atoms sim.forth _ h
  rintro _ rfl
  exact Game.reverse_complement (sim.forth A rfl) det

theorem determined_iff (det : ∀ s, M.DeterminedAt A s)
    (a : M.ImageFinite) (b : N.ImageFinite) (s t) :
    M.NextInclusion N (· = A) (· = (fun i => ¬ A i)) s t ↔
      ∃ R, M.SimulationFor N (· = A) R ∧ R s t := by
  constructor
  · intro h
    exact ⟨_,inclusion_forward M N _ _ a b,h⟩
  · rintro ⟨R,sim,h⟩ f ok
    exact determined_transfer M N A sim (fun {_ _} _ => det _) h f (Formula.supported_next ok).2

theorem turn_based_source (turns : M.TurnBased)
    (a : M.ImageFinite) (b : N.ImageFinite) (s t) :
    M.NextInclusion N (· = A) (· = (fun i => ¬ A i)) s t ↔
      M.PositiveTheory N (· = A) s t := by
  rw [positive_iff_simulated _ _ _ a b]
  apply determined_iff M N A _ a b
  intro u
  obtain ⟨_,ctrl⟩ := turns.exists_controller u
  exact Game.determined_of_controller ctrl A

end ATL.Model
