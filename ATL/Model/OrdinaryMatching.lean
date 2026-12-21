import ATL.Model.CoalitionSimulation
import ATL.CTL.Embedding

/-! Ordinary successor matching is embedded at the two extreme coalitions.
The empty coalition reverses the direction of the test. -/
namespace ATL.Game.Ordinary
variable {A S T : Type}
variable (G : Game A S) (H : Game A T) (R : S → T → Prop)

def forth := ∀ ⦃s t⦄, R s t → ∀ u, G.Edge s u → ∃ v, H.Edge t v ∧ R u v

theorem grand_outcome (s : S) (m : G.CoalitionMove (fun _ => True) s) (u : S) :
    G.moveOutcome (fun _ => True) s m u ↔ G.next s (fun a => m a trivial) = u := by
  constructor
  · rintro ⟨j,h,rfl⟩
    exact congrArg (G.next s) (funext fun a => (h a trivial).symm)
  · exact fun h => ⟨_,fun _ _ => rfl,h⟩

theorem empty_outcome (s : S) (m : G.CoalitionMove (fun _ => False) s) (u : S) :
    G.moveOutcome (fun _ => False) s m u ↔ G.Edge s u :=
  ⟨fun ⟨j,_,e⟩ => ⟨j,e⟩,fun ⟨j,e⟩ => ⟨j,fun _ no => no.elim,e⟩⟩

theorem grand : G.MatchesFor H R (fun _ => True) ↔ forth G H R := by
  constructor
  · intro step s t rel u hu
    obtain ⟨j,rfl⟩ := hu
    obtain ⟨m,h⟩ := step rel (fun a _ => j a)
    obtain ⟨x,hx,r⟩ := h _ ((grand_outcome H t m _).mpr rfl)
    rw [grand_outcome] at hx
    exact ⟨_,⟨_,rfl⟩,hx.symm ▸ r⟩
  · intro step s t rel m
    obtain ⟨_,⟨j,rfl⟩,g⟩ := step rel _ ⟨fun a => m a trivial,rfl⟩
    refine ⟨fun a _ => j a,fun v hv => ?_⟩
    rw [grand_outcome] at hv
    exact ⟨_,(grand_outcome G s m _).mpr rfl,hv ▸ g⟩

theorem empty : G.MatchesFor H R (fun _ => False) ↔ forth H G (fun t s => R s t) := by
  constructor
  · intro step t s rel v hv
    obtain ⟨m,h⟩ := step rel (fun _ no => no.elim)
    obtain ⟨u,hu,r⟩ := h v ((empty_outcome H t m v).mpr hv)
    exact ⟨u,(empty_outcome G s _ u).mp hu,r⟩
  · intro step s t rel m
    refine ⟨fun _ no => no.elim,fun v hv => ?_⟩
    obtain ⟨u,hu,r⟩ := step rel v ((empty_outcome H t _ _).mp hv)
    exact ⟨u,(empty_outcome G s m u).mpr hu,r⟩

end ATL.Game.Ordinary
