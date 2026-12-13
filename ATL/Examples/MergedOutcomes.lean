import ATL.Game.StrategyUnion
import ATL.Game.CoStrategy

/-! A two-player Boolean game in which different profiles have the same
successor. Separate outcome witnesses need not be jointly compatible. -/
namespace ATL.Examples.MergedOutcomes

def game : Game Bool Bool where
  Action _ _ := Bool
  actionNonempty _ _ := ⟨false⟩
  next _ j := xor (j false) (j true)

def left : game.Strategy (· = false) := fun _ _ _ _ => false
def right : game.Strategy (· = true) := fun _ _ _ _ => true

theorem separate_but_not_joint :
    let path := fun _ : Nat => false
    game.Outcome _ false left path ∧ game.Outcome _ false right path ∧
      ¬ game.Outcome _ false (game.unionStrategy left right) path := by
  refine ⟨⟨rfl, fun _ => ⟨fun _ => false, fun _ _ => rfl, rfl⟩⟩,
    ⟨rfl, fun _ => ⟨fun _ => true, fun _ _ => rfl, rfl⟩⟩, ?_⟩
  intro out
  obtain ⟨j,ok,eq⟩ := out.2 0
  have pair := (game.compatible_union_iff left right _ _ (by rintro _ rfl h; contradiction) j).mp ok
  have l : j false = false := pair.1 false rfl
  have r : j true = true := pair.2 true rfl
  change xor (j false) (j true) = false at eq
  simp [l,r] at eq

/-- Complete a proposal x by the profile (x, false), whose successor is x. -/
def keepFirst : game.CompletionStrategy (· = false) :=
  fun _ _ m => ⟨fun a => if a then false else m false rfl, by rintro _ rfl; rfl⟩

/-- A fixed strategy and co-strategy separately admit 0,1,1,… but their
joint play starts 0,0. The witnesses for the first proposal disagree. -/
theorem coOutcome_intersection_gap :
    let A := fun a => a = false
    let R := game.projectStrategy A keepFirst
    let u := fun n : Nat => decide (n ≠ 0)
    game.Outcome A false left u ∧ game.CoOutcome A false R u ∧
      ¬ game.JointPlay A false left R u := by
  refine ⟨⟨rfl, fun _ => ⟨fun a => a, by rintro _ rfl; rfl, ?_⟩⟩,
    ⟨rfl, fun _ => ⟨fun _ _ => true, ?_⟩⟩, ?_⟩
  · simp [game]
  · simp [Game.projectStrategy, Game.projectMove, keepFirst, game]
  · intro h
    exact Bool.false_ne_true (h.2 0)

end ATL.Examples.MergedOutcomes
