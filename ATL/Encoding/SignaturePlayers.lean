import ATL.Encoding.SignatureSharp
import ATL.Encoding.ArrivalMass
import ATL.Model.ArrivalBudget
import ATL.Encoding.ListedProfileWitness

namespace ATL.Encoding.Listed.Signature

open FiniteCGS.Stress Wire.Pull.Path

/-- At every structural size from two up, even an optimal valid
same-player listed target must charge this many memberships. -/
theorem player_floor (f : Nat → Nat) (d : Nat) :
    let k := f (1+(d+1))
    let G := loop k d
    1+G.transitionCount = 1+(d+1) ∧
    ∀ y : Source, y.Valid → y.players.val = k+1 →
      f (1+G.transitionCount)+2 ≤ Sets.size y := by
  intro k G
  have e : G.transitionCount = d+1 := FiniteCGS.Stress.entries k d
  rw [e]
  refine ⟨rfl,fun y ok h => ?_⟩
  have := Forward.signature y ok
  have := y.states.property
  unfold k at h
  omega

theorem single_reduced (k : Nat) : Sets.Reduced (single k) := by
  change ∀ _ : Fin 1, ∀ _ : Fin (k+1), Sets.Simple [[(0 : Fin 1)]]
  simp [Sets.Simple]

theorem single_size_exact (k : Nat) : Sets.size (single k) = k+2 := by
  rw [Sets.size,Sets.count_eq _ (single_reduced k)]
  have e : (single k).memberships = k+1 := by
    change (singletonRow (k+1)).weight + 0 = _
    simp [Row.weight,singletonRow,mass,List.map_const',List.sum_replicate_nat]
  rw [e]
  change 1 + (k+1) = _
  omega

/-- The extra d actions have no observable effect, so the floor is
attainable without storing them. -/
theorem player_sharp (k d : Nat) :
    let X := single k
    X.Valid ∧ Sets.Reduced X ∧ Sets.size X = k+2 ∧
    (loop k d).toModel.AlternatingBisimulation
      (X.system (single_valid k)).toModel (fun _ _ => True) := by
  refine ⟨single_valid k,single_reduced k,single_size_exact k,
    ⟨?_,universal ..,universal ..⟩⟩
  intro s t _ i
  have : i = (⟨0,(single k).atoms.property⟩ : Fin (single k).atoms.val) :=
    @Subsingleton.elim (Fin 1) _ _ _
  subst i
  exact ⟨fun _ => rfl,fun _ => trivial⟩

end ATL.Encoding.Listed.Signature
