import ATL.Model.DeterminedSimulation

/-! A converse for uniform transfer. One atom, a common carrier and
the identity relation already suffice to test one-step determinacy. -/
namespace ATL.Game
variable {Agent S : Type}
variable (G : Game Agent S) (A : Agent → Prop)

/-- Retain one completion per coalition move. At the specified state
choose a completion outside P. No new successor is introduced. -/
theorem restrict_replies (s : S) (P : S → Prop) (h : ¬ G.cpre A P s) :
    ∃ H : Game Agent S, G.MatchesFor H Eq A ∧
      (∀ t u, H.Edge t u → G.Edge t u) ∧ ∀ j, ¬ P (H.next s j) := by
  classical
  have one (t : S) (m : G.CoalitionMove A t) :
      ∃ j, G.Compatible A t m j ∧ (t = s → ¬ P (G.next t j)) := by
    by_cases e : t = s
    · subst t
      apply Classical.byContradiction
      intro none
      exact h ⟨m,fun j hj => Classical.byContradiction fun no =>
        none ⟨j,hj,fun _ => no⟩⟩
    · obtain ⟨j,hj⟩ := G.exists_completion A t m
      exact ⟨j,hj,fun a => (e a).elim⟩
  let pick := fun t m => Classical.choose (one t m)
  let H : Game Agent S := { G with next := fun t j => G.next t (pick t (fun a _ => j a)) }
  refine ⟨H,?_,?_,fun j => (Classical.choose_spec (one s (fun a _ => j a))).2 rfl⟩
  · rintro t _ rfl m
    refine ⟨m,?_⟩
    rintro _ ⟨j,hj,rfl⟩
    have e : (fun a (_ : A a) => j a) = m := funext fun a => funext (hj a)
    refine ⟨_,⟨pick t m,(Classical.choose_spec (one t m)).1,rfl⟩,?_⟩
    change G.next t (pick t m) = G.next t (pick t (fun a _ => j a))
    rw [e]
  · rintro t _ ⟨j,rfl⟩
    exact ⟨pick t (fun a _ => j a),rfl⟩

theorem determined_iff_reverse :
    (∀ s, G.DeterminedAt A s) ↔
      ∀ H : Game Agent S, G.MatchesFor H Eq A →
        H.MatchesFor G Eq (fun a => ¬ A a) := by
  constructor
  · intro det H h
    intro t s e m
    obtain ⟨k,g⟩ := reverse_complement h (fun {_ _} _ => det _) e.symm m
    refine ⟨k,fun u hu => ?_⟩
    obtain ⟨v,hv,r⟩ := g u hu
    exact ⟨v,hv,r.symm⟩
  · intro rev s P h
    obtain ⟨H,f,_,avoid⟩ := restrict_replies G A s P h
    obtain ⟨n,g⟩ := rev H f (s := s) rfl (fun a _ => Classical.choice (H.actionNonempty s a))
    refine ⟨n,fun j hj => ?_⟩
    obtain ⟨v,⟨k,_,e⟩,r⟩ := g _ ⟨j,hj,rfl⟩
    rw [← r,← e]
    exact avoid k

end ATL.Game
