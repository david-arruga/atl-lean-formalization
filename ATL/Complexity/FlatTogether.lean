import ATL.Complexity.FlatBallotTest

/-! Simultaneous one-step responses. A single challenged coalition contains the participants of every active positive demand. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {k p n : Nat} {S : Type}

theorem together (G : Game (Fin n) S) (s : S) (A : Word → Fin n → Prop)
    (T : Word → S → Prop) (win block : Word → Prop)
    (ok : ∀ u, win u → G.cpre (A u) (T u) s)
    (bad : ∀ u, block u → ¬ G.cpre (A u) (T u) s)
    (apart : ∀ u v, win u → win v → ∀ i, A u i → A v i → u = v)
    (one : ∀ u v, block u → block v → u = v)
    (cover : ∀ u v, win u → block v → ∀ i, A u i → A v i) :
    ∃ j : (a : Fin n) → G.Action s a,
      (∀ u, win u → T u (G.next s j)) ∧ (∀ u, block u → ¬ T u (G.next s j)) := by
  classical
  have act (i : Fin n) : ∃ a : G.Action s i, ∀ u (h : win u) (e : A u i),
      a = (ok u h).choose i e := by
    by_cases b : ∃ u, win u ∧ A u i
    · obtain ⟨u,h,e⟩ := b
      refine ⟨(ok u h).choose i e,?_⟩
      intro v g l
      cases apart u v h g i e l
      rfl
    · exact ⟨Classical.choice (G.actionNonempty s i),fun u h e => (b ⟨u,h,e⟩).elim⟩
  let a := fun i => (act i).choose
  have works (j : (i : Fin n) → G.Action s i)
      (e : ∀ u, win u → ∀ i, A u i → j i = a i) :
      ∀ u, win u → T u (G.next s j) :=
    fun u h => (ok u h).choose_spec j fun i l => (e u h i l).trans ((act i).choose_spec u h l)
  by_cases b : ∃ u, block u
  · obtain ⟨u,h⟩ := b
    have d := bad u h
    unfold Game.cpre at d
    obtain ⟨j,e,r⟩ := Classical.not_forall.mp (not_exists.mp d (fun i _ => a i)) |>.imp
      (fun _ z => Classical.not_imp.mp z)
    refine ⟨j,works j (fun v g i l => e i (cover v u g h i l)),?_⟩
    intro v g
    cases one u v h g
    exact r
  · exact ⟨a,works a (fun _ _ _ _ => rfl),fun u h => (b ⟨u,h⟩).elim⟩

theorem grandFailure (G : Game (Fin n) S) (s : S) {A : Fin n → Prop} {T : S → Prop}
    (h : ¬ G.cpre A T s) (all : ∀ i, A i) (j : (a : Fin n) → G.Action s a) :
    ¬ T (G.next s j) := by
  intro t
  apply h
  refine ⟨fun a _ => j a,fun l e => ?_⟩
  rwa [show l = j from funext (fun a => e a (all a))]

end ATL.Complexity.FlatSAT
