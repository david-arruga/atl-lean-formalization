import ATL.Model.FiniteEvaluation
import ATL.Examples.InfiniteBranching

namespace ATL.FiniteClock.Tests

open Examples.InfiniteBranching

/-- GKR18 Example 3.11 at the actual game-strategy endpoint. -/
theorem separation :
    model.Satisfies (.eventually () nobody (.atom ())) .root ∧
    FalsifierWins model (.eventually () nobody (.atom ())) .root := by
  refine ⟨eventual, ?_⟩
  rw [falsifier_iff_not_region, ← verifier_iff_region, verifier_eventually]
  have eq : VerifierWins model (.atom ()) = diagonal :=
    funext fun s => propext (verifier_iff_region model (.atom ()) s)
  rw [eq]
  exact fun ⟨n, h⟩ => no_finite_layer n h

def drop : Model Unit Bool Unit where
  Action _ _ := Unit
  actionNonempty _ _ := ⟨()⟩
  next _ _ := false
  label b _ := b = true

private abbrev p : Formula Unit Unit := .atom ()

/-- Zero would suffice for the wrong controller. A budget of one
already refutes G, even though F is won immediately. -/
theorem clock_order :
    releaseLayer drop.toGame nobody (fun _ => False) (region drop p) 0 true ∧
    VerifierWins drop (.eventually () nobody p) true ∧
    FalsifierWins drop (.always nobody p) true ∧
    VerifierWins drop (.neg (.always nobody p)) true := by
  have lose : ¬ region drop (.always nobody p) true := by
    intro h
    obtain ⟨_, m, win⟩ := (always_succ drop.toGame nobody (region drop p) 0 true).mp (h 1)
    exact Bool.false_ne_true (win (fun _ => ()) (fun _ h => h.elim))
  exact ⟨rfl, (verifier_eventually ..).mpr ⟨0, (verifier_iff_region ..).mpr rfl⟩,
    (falsifier_iff_not_region ..).mpr lose, (verifier_iff_region ..).mpr lose⟩

/-- If both exits are offered, the controller tests the right operand first. -/
theorem priority (G : Game Unit Bool) (v : Offer G nobody) (w : Reply G nobody)
    (hv : v.stop 0 true = true) (hw : w.stop 0 true = true) :
    playU v w (fun _ => False) (fun _ => True) 1 true ∧
    ¬ playR v w (fun _ => True) (fun _ => False) 1 true := by
  simp [playU, playR, hv, hw]

#print axioms separation
#print axioms clock_order
#print axioms priority
end ATL.FiniteClock.Tests
