import ATL.Model.Transfer

/-! Adding copies of existing actions at a fixed state space preserves ATL.
The projection and its section act separately on each agent's choice. -/
namespace ATL.Model
variable {Agent Act Copy State Atom : Type}

private theorem enforces_action_copies (legal : Nonempty Act) (copies : Nonempty Copy)
    (project : Copy → Act) (embed : Act → Copy) (sectionLaw : ∀ a, project (embed a) = a)
    (δ : State → (Agent → Act) → State) (V : State → Atom → Prop)
    (C : Agent → Prop) (s : State) (P : (Nat → State) → Prop) :
    (ofTransition legal δ V).Enforces C s P ↔
    (ofTransition copies (fun t j => δ t (project ∘ j)) V).Enforces C s P := by
  classical
  constructor
  · rintro ⟨F, win⟩
    refine ⟨fun past t a ha => embed (F past t a ha), fun path out => win path ⟨out.1, ?_⟩⟩
    intro i
    obtain ⟨j, agree, step⟩ := out.2 i
    exact ⟨project ∘ j, fun a ha => (congrArg project (agree a ha)).trans (sectionLaw _), step⟩
  · rintro ⟨F, win⟩
    refine ⟨fun past t a ha => project (F past t a ha), fun path out => win path ⟨out.1, ?_⟩⟩
    intro i
    obtain ⟨j, agree, step⟩ := out.2 i
    let m := F (Game.past path i) (path i)
    let k (a : Agent) : Copy := if ha : C a then m a ha else embed (j a)
    have back : project ∘ k = j := by
      funext a
      change project (k a) = j a
      by_cases ha : C a
      · simp [k, ha]; exact (agree a ha).symm
      · simp [k, ha]; exact sectionLaw _
    exact ⟨k, fun a ha => by simp [k, ha, m], (congrArg (δ (path i)) back).trans step⟩

/-- Adding actions interpreted as copies preserves the truth of every formula
on the same state histories. A section ensures all original choices remain. -/
theorem satisfies_action_copies (legal : Nonempty Act) (copies : Nonempty Copy)
    (project : Copy → Act) (embed : Act → Copy) (sectionLaw : ∀ a, project (embed a) = a)
    (δ : State → (Agent → Act) → State) (V : State → Atom → Prop) (f : Formula Agent Atom) :
    (ofTransition legal δ V).Satisfies f =
    (ofTransition copies (fun t j => δ t (project ∘ j)) V).Satisfies f := by
  let M := ofTransition legal δ V
  let N := ofTransition copies (fun t j => δ t (project ∘ j)) V
  have enforce := enforces_action_copies legal copies project embed sectionLaw δ V
  induction f with
  | atom => rfl
  | neg f ih =>
    change (fun s => ¬ M.Satisfies f s) = (fun s => ¬ N.Satisfies f s)
    rw [show M.Satisfies f = N.Satisfies f from ih]
  | disj f g ih jh =>
    change (fun s => M.Satisfies f s ∨ M.Satisfies g s) = (fun s => N.Satisfies f s ∨ N.Satisfies g s)
    rw [show M.Satisfies f = N.Satisfies f from ih, show M.Satisfies g = N.Satisfies g from jh]
  | next C f ih | always C f ih =>
    funext s
    simp only [Satisfies, ih]
    exact propext (enforce C s _)
  | «until» C f g ih jh =>
    funext s
    simp only [Satisfies, ih, jh]
    exact propext (enforce C s _)

end ATL.Model
