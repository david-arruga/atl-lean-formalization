import ATL.Model.DeterminacyConverse

namespace ATL.Game
variable {Agent S : Type}
variable (G : Game Agent S) (A : Agent → Prop)

def observe (P : S → Prop) : Model Agent S Unit := ⟨G,fun s _ => P s⟩

/-- Uniform preservation of this one dual-next test under identity
simulations is equivalent to one-step determinacy of the source.
The target can be restricted to the same states and a subset of edges. -/
theorem determined_iff_dual :
    (∀ s, G.DeterminedAt A s) ↔
      ∀ (H : Game Agent S) (P : S → Prop) (s : S), G.MatchesFor H Eq A →
        (∀ t u, H.Edge t u → G.Edge t u) →
        let f : Formula Agent Unit := .dualNext (fun a => ¬ A a) (.atom ())
        (observe G P).Satisfies f s → (observe H P).Satisfies f s := by
  constructor
  · intro det H P s h _ f
    have sim : (observe G P).SimulationFor (observe H P) (· = A) Eq := by
      constructor
      · intro t u e p; cases e; rfl
      · rintro _ rfl; exact h
    exact Model.determined_transfer _ _ A sim (fun {_ _} _ => det _) rfl f ⟨rfl,trivial⟩
  · intro tr s P h
    obtain ⟨H,f,sub,avoid⟩ := restrict_replies G A s P h
    apply Classical.byContradiction
    intro no
    let B := fun a => ¬ A a
    have hit : H.cpre B (fun u => ¬ P u) s :=
      ⟨fun a _ => Classical.choice (H.actionNonempty s a),fun j _ => avoid j⟩
    exact tr H P s f sub
      (fun yes => no (((observe G P).satisfies_next_iff_cpre ..).mp yes))
      (((observe H P).satisfies_next_iff_cpre ..).mpr hit)

end ATL.Game
