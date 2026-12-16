import ATL.Complexity.ModelChecking

/-! Indexed dense tables and syntax trees, charging all three
preparatory passes. No cached input hypothesis is needed. -/
namespace ATL.Complexity.ModelCheckingDense
open Encoding WordPath SharedTable ATLBound
open PrefixImage (Image)
open IndexMemory (Bank)
open PrefixBuildTrace (strategic)
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "P" => x.atoms.val
variable (f : InputFormula x.players.val x.atoms.val)
local notation "N" => f.decode.nodeCount
variable (t : MenuBanks.Table) (old : Image) (u : IndexKernel.Input)
  (scratch ids bits out : Bank)
local notation "D" => TreeDriver.Data.mk (dense x) u ids bits out
local notation "B" => LabelSchedule.limit K Q P M f.decode.nodeCount
local notation "T" => strategic (Instructions.code f)
open IndexedMeter IndexedTime

def DenseTime (prices : Prices) (time : Nat) :=
  Within x f (LabelBoot.machine D (.dense t) old f) (.converting (.load 0 0 scratch))
    (max (LabelPackRow.limit Q P) (B)) (LabelBoot.run D (.dense t) old f scratch)
    out IndexedCost.dense prices time

/-- Linear product bound on dense tables for any fixed signature bounds. -/
theorem linear (prices : Prices) (k p : Nat) :
    ∃ C : Nat, 0 < C ∧ ∀ (y : GameInput) (g : InputFormula y.players.val y.atoms.val),
      y.players.val ≤ k → y.atoms.val ≤ p →
      ∀ (table : MenuBanks.Table) (image : Image) (a : IndexKernel.Input) (z i j o : Bank),
      DenseTime y g table image a z i j o prices (C*y.game.transitionCount*g.decode.nodeCount) := by
  obtain ⟨c,_,h⟩ := DenseLinear.linear k p
  refine ⟨ceiling prices*(c+2),Nat.mul_pos (by unfold ceiling; omega) (by omega),?_⟩
  intro y g hk hp table image a z i j o
  have r := h y g hk hp table image a z i j o
  rw [Nat.mul_assoc] at r ⊢
  exact measure _ _ _ _ _ _ _ _ _ (product y g) r

/-- Uniform dense bound displaying alphabet, menus and mask copying. -/
theorem uniform (prices : Prices) :
    ∃ C : Nat, 0 < C ∧ ∀ (y : GameInput) (g : InputFormula y.players.val y.atoms.val)
      (table : MenuBanks.Table) (image : Image) (a : IndexKernel.Input) (z i j o : Bank),
      DenseTime y g table image a z i j o prices
        (C*(y.game.transitionCount*g.decode.nodeCount + y.states.val*y.players.val +
          y.states.val*y.atoms.val + y.players.val*strategic (Instructions.code g))) := by
  obtain ⟨c,_,h⟩ := DenseLinear.uniform
  refine ⟨ceiling prices*(c+2),Nat.mul_pos (by unfold ceiling; omega) (by omega),?_⟩
  intro y g table image a z i j o
  have l := product y g
  exact measure _ _ _ _ _ _ _ _ _ (by omega) (h y g table image a z i j o)

theorem satisfies (prices : Prices) (time : Nat)
    (h : DenseTime x f t old u scratch ids bits out prices time) (s : Fin Q) :
    (LabelBoot.run D (.dense t) old f scratch time).map (fun w => w s.val) = some 1 ↔
      x.game.toModel.Satisfies f.decode s :=
  IndexedTime.result _ _ _ _ _ _ _ _ _ time h s

end ATL.Complexity.ModelCheckingDense
