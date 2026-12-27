import ATL.Complexity.FlatLegal

/-! Unite disjoint winning strategies on histories, then play against at most one challenged coalition. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}
variable (M : Model (Fin n) S (Fin p)) (s : S)
open Game (past)

theorem concur (A : Word → Fin n → Prop) (T : Word → (Nat → S) → Prop) (win block : Word → Prop)
    (ok : ∀ u, win u → M.Enforces (A u) s (T u))
    (bad : ∀ u, block u → ¬ M.Enforces (A u) s (T u))
    (apart : ∀ u v, win u → win v → ∀ i, A u i → A v i → u = v)
    (one : ∀ u v, block u → block v → u = v)
    (cover : ∀ u v, win u → block v → ∀ i, A u i → A v i) :
    ∃ v, legal M s v ∧ (∀ u, win u → T u v) ∧ (∀ u, block u → ¬ T u v) := by
  classical
  have act (xs : List S) (b : S) (i : Fin n) : ∃ a : M.Action b i, ∀ u (h : win u) (e : A u i),
      a = (ok u h).choose xs b i e := by
    by_cases q : ∃ u, win u ∧ A u i
    · obtain ⟨u,h,e⟩ := q
      refine ⟨(ok u h).choose xs b i e,?_⟩
      intro v g l
      cases apart u v h g i e l
      rfl
    · exact ⟨Classical.choice (M.actionNonempty b i),fun u h e => (q ⟨u,h,e⟩).elim⟩
  let F := fun (C : Fin n → Prop) (xs : List S) (b : S) i (_ : C i) => (act xs b i).choose
  have works (C : Fin n → Prop) (a : ∀ u, win u → ∀ i, A u i → C i)
      (v) (o : M.Outcome C s (F C) v) : ∀ u, win u → T u v := by
    intro u h
    apply (ok u h).choose_spec v
    refine ⟨o.1,fun i => ?_⟩
    obtain ⟨j,t,e⟩ := o.2 i
    exact ⟨j,fun b l => (t b (a u h b l)).trans ((act _ _ b).choose_spec u h l),e⟩
  by_cases b : ∃ u, block u
  · obtain ⟨u,h⟩ := b
    have d := bad u h
    unfold Model.Enforces at d
    obtain ⟨v,e,r⟩ := Classical.not_forall.mp (not_exists.mp d (F (A u))) |>.imp
      (fun _ z => Classical.not_imp.mp z)
    refine ⟨v,legal_of M s e,works _ (fun j a => cover j u a h) v e,?_⟩
    intro w g
    cases one u w h g
    exact r
  · obtain ⟨v,e⟩ := M.outcome_nonempty _ s (F (fun _ => True))
    exact ⟨v,legal_of M s e,works _ (fun _ _ _ _ => trivial) v e,fun u h => (b ⟨u,h⟩).elim⟩

end ATL.Complexity.FlatSAT.Temporal
