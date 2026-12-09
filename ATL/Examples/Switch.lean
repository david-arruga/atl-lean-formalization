import ATL.Game.Coalition

/-!
A one-player, two-state switch. At each step the player chooses its next value.
The sole atom says the switch is on. Import this module to use the examples.
-/
namespace ATL.Examples.Switch

/-- States and actions are Boolean. The sole player controls the next state. -/
def model : Model Unit Bool Unit where
  Action := fun _ _ => Bool
  actionNonempty := fun _ _ => ⟨false⟩
  next := fun _ j => j ()
  label := fun s _ => s = true

abbrev on : Formula Unit Unit := .atom ()
abbrev player : Unit → Prop := fun _ => True
abbrev nobody : Unit → Prop := fun _ => False

/-- Setting the switch to on guarantees the atom at the next state. -/
theorem player_next_on (s : Bool) : model.Satisfies (.next player on) s := by
  apply (model.satisfies_next_iff_cpre player on s).mpr
  exact ⟨fun _ _ => true, fun _ hj => hj () trivial⟩

/-- Even under an arbitrary empty-coalition strategy, the switch may stay off. -/
theorem off_outcome (F : model.toGame.Strategy nobody) :
    model.Outcome nobody false F (fun _ => false) := by
  refine ⟨rfl, fun _ => ⟨fun _ => false, ?_, rfl⟩⟩
  exact fun _ ha => False.elim ha

/-- Staying off satisfies the left operand forever but never fulfils strong until. -/
theorem nobody_cannot_force_until_on :
    ¬ model.Satisfies (.until nobody (.neg on) on) false := by
  rintro ⟨F, hF⟩
  obtain ⟨_, hOn, _⟩ := hF _ (off_outcome F)
  exact Bool.noConfusion (show false = true from hOn)

/-- The player can maintain the off state for all time, including time zero. -/
theorem player_always_off : model.Satisfies (.always player (.neg on)) false := by
  refine ⟨fun _ _ _ _ => false, ?_⟩
  intro path hp n
  have hoff : path n = false := by
    cases n with
    | zero => exact hp.1
    | succ k =>
      obtain ⟨j, hj, hnext⟩ := hp.2 k
      exact hnext.symm.trans (hj () trivial)
  change ¬ path n = true
  simp [hoff]

/-- Separate choices by the same agent witness the two premises, while their
conjunction is impossible. Disjointness in superadditivity is essential. -/
theorem overlapping_guarantees (s : Bool) :
    model.Satisfies (.next player on) s ∧ model.Satisfies (.next player (.neg on)) s ∧
    ¬ model.Satisfies (.next player (.conj on (.neg on))) s := by
  refine ⟨player_next_on s, (model.satisfies_next_iff_cpre ..).mpr ?_, ?_⟩
  · refine ⟨fun _ _ => false, fun j hj => ?_⟩
    change j () ≠ true
    rw [hj () trivial]
    exact Bool.false_ne_true
  · rw [model.satisfies_next_iff_cpre]
    intro h
    apply model.not_cpre_false player s
    apply model.cpre_mono player _ h
    intro t ht
    obtain ⟨hon, hoff⟩ := (model.satisfies_conj ..).mp ht
    exact hoff hon

end ATL.Examples.Switch
