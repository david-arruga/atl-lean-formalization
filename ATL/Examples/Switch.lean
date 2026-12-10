import ATL.Model.UnfoldingStrategy
import ATL.Game.Coalition
import ATL.Model.Bisimulation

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

/-- At the off state the atom agrees with falsity, but strategic next
distinguishes the two formulas there. -/
theorem root_agreement_insufficient :
    (model.Satisfies on false ↔ model.Satisfies (.falsity ()) false) ∧
    model.Satisfies (.next player on) false ∧
    ¬ model.Satisfies (.next player (.falsity ())) false := by
  refine ⟨iff_of_false Bool.false_ne_true (model.not_satisfies_falsity () false), player_next_on _, ?_⟩
  rw [model.satisfies_next_iff_cpre]
  exact fun force => model.not_cpre_false player _ (model.cpre_mono player
    (fun t hit => model.not_satisfies_falsity () t hit) force)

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

/-- The extra bit records the preceding value. An illuminated switch offers
a third button, which has the same effect as the second one. -/
private def buttons (s : Bool × Bool) := if s.1 then 3 else 2

private def press {s : Bool × Bool} (k : Fin (buttons s)) : Bool := k.val != 0

private def button (s : Bool × Bool) (v : Bool) : Fin (buttons s) :=
  ⟨if v then 1 else 0, by cases s with | mk a b => cases a <;> cases v <;> decide +revert⟩

private theorem press_button (s : Bool × Bool) (v : Bool) : press (button s v) = v := by
  cases v <;> rfl

def switchWithHistory : Model Unit (Bool × Bool) Unit where
  Action s _ := Fin (buttons s)
  actionNonempty s _ := ⟨button s false⟩
  next s j := (press (j ()), s.1)
  label s _ := s.1 = true

/-- Forgetting the preceding value relates the original switch to the one
with redundant controls, even though its action menu varies by state. -/
theorem switch_bisimulation : Model.AlternatingBisimulation model switchWithHistory
    (fun s t => s = t.1) := by
  classical
  constructor
  · intro s t h p; exact h ▸ Iff.rfl
  · intro s t _ C m
    refine ⟨fun a ha => button t (m a ha), ?_⟩
    rintro _ ⟨j, agree, rfl⟩
    refine ⟨_, ⟨fun a => press (j a), ?_, rfl⟩, rfl⟩
    intro a ha
    exact (congrArg press (agree a ha)).trans (press_button t _)
  · intro t s _ C m
    refine ⟨fun a ha => press (m a ha), ?_⟩
    rintro _ ⟨j, agree, rfl⟩
    let k (a : Unit) : Fin (buttons t) := if ha : C a then m a ha else button t (j a)
    refine ⟨_, ⟨k, fun a ha => by simp [k, ha], rfl⟩, ?_⟩
    change j () = press (k ())
    by_cases h : C ()
    · simp [k, h]; exact agree () h
    · simp [k, h]; exact (press_button t _).symm

theorem switchWithHistory_agrees (f : Formula Unit Unit) (current previous : Bool) :
    model.Satisfies f current ↔ switchWithHistory.Satisfies f (current, previous) :=
  switch_bisimulation.satisfies_iff f rfl

/-- Starting off, stay off for one step and switch on at the second step.
The two decisions occur at the same original state but different history nodes. -/
theorem delayed_switch_memory :
    let P := fun path : Nat → Bool => path 1 = false ∧ path 2 = true
    (model.unfolding false).EnforcesPositional player (.root _ false)
      (fun v => P (fun i => (v i).last)) ∧ ¬ model.EnforcesPositional player false P := by
  dsimp only
  constructor
  · apply (model.enforces_iff_positional_unfolding player false (fun v => v 1 = false ∧ v 2 = true)).mp
    let path := fun i : Nat => decide (i = 2)
    have legal : CTL.PathFrom model.Edge false path := ⟨rfl, fun i => ⟨fun _ => path (i+1), rfl⟩⟩
    obtain ⟨F,unique⟩ := model.grand_strategy_for_path legal
    exact ⟨F, fun v out => (unique v).mp out ▸ And.intro rfl rfl⟩
  · rintro ⟨move,wins⟩
    obtain ⟨v,out⟩ := model.outcome_nonempty player false (fun _ => move)
    obtain ⟨off,onAtTwo⟩ := wins v out
    have next (i : Nat) : v (i+1) = move (v i) () trivial := by
      obtain ⟨j,agree,step⟩ := out.2 i
      exact step.symm.trans (agree () trivial)
    have first := next 0
    have second := next 1
    rw [out.1, off] at first
    rw [off, onAtTwo] at second
    exact Bool.false_ne_true (first.trans second.symm)

end ATL.Examples.Switch
