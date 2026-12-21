import ATL.Model.SignedInclusion
import ATL.Game.TurnBased

namespace ATL.Game
variable {Agent S T : Type}

/-- One-step determinacy at one state for a specified coalition. -/
def DeterminedAt (G : Game Agent S) (A : Agent → Prop) (s : S) :=
  ∀ P, ¬ G.cpre A P s → G.cpre (fun a => ¬ A a) (fun u => ¬ P u) s

theorem determined_of_controller {G : Game Agent S} {s : S} {i : Agent}
    (ctrl : G.Controls s i) (A : Agent → Prop) : G.DeterminedAt A s :=
  fun P => (ctrl.cpre_duality A P).mp

/-- Only related source states need to be determined. For a fixed
complement move in H, let bad be the source states with no related
outcome of that move. A cannot force bad in G. -/
theorem reverse_complement {G : Game Agent S} {H : Game Agent T}
    {R : S → T → Prop} {A : Agent → Prop}
    (f : G.MatchesFor H R A) (det : ∀ ⦃s t⦄, R s t → G.DeterminedAt A s) :
    H.MatchesFor G (fun t s => R s t) (fun a => ¬ A a) := by
  classical
  intro t s h n
  let good := fun u => ∃ v, H.moveOutcome (fun a => ¬ A a) t n v ∧ R u v
  have stop : ¬ G.cpre A (fun u => ¬ good u) s := by
    rintro ⟨m,force⟩
    obtain ⟨k,matchReply⟩ := f h m
    let j := fun a => if e : A a then k a e else n a e
    obtain ⟨u,hu,r⟩ := matchReply _ ⟨j,fun a e => by simp [j,e],rfl⟩
    obtain ⟨i,hi,rfl⟩ := hu
    exact force i hi ⟨_,⟨j,fun a e => by simp [j,e],rfl⟩,r⟩
  obtain ⟨m,force⟩ := det h _ stop
  refine ⟨m,?_⟩
  rintro _ ⟨j,hj,rfl⟩
  exact Classical.byContradiction (force j hj)

end ATL.Game
