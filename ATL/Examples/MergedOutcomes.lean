import ATL.Game.StrategyUnion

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

end ATL.Examples.MergedOutcomes
