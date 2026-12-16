import ATL.Complexity.MenuForced

/-! No player-independent multiple of profiles times nodes clocks
this dense driver. This is a statement about one preparation policy. -/
namespace ATL.Complexity.MenuSeparation
open Encoding SharedTable WordPath MenuPipeline MenuForced

theorem early {α : Type} {a : Machine α} {s z : α} {B n j : Nat}
    (p : Path a B s n z) (lt : j < n) : a.halt (execute a j s) = false := by
  induction p generalizing j with
  | refl => omega
  | step live _ _ ih =>
    cases j with
    | zero => exact live
    | succ j =>
      rw [execute,if_neg (by simp [live])]
      exact ih (by omega)

def input (x : GameInput) (u : IndexKernel.Input) (ids bits out : IndexMemory.Bank) :
    NextDriver.Input x.players.val x.states.val x.atoms.val :=
  ⟨dense x,RegionRoot.code x.formula,u,ids,bits,out⟩

theorem timeout (x : GameInput) (t : MenuBanks.Table)
    (u : IndexKernel.Input) (ids bits out : IndexMemory.Bank)
    (j : Nat) (lt : j < MenuSetup.time (dense x)) :
    MenuAnswer.run t (input x u ids bits out) j = none := by
  obtain ⟨r,_,_,_,_,h,_⟩ := MenuComparison.coupled x t u ids bits out x.formula
  have e := early (j := j) h (by omega)
  let y := input x u ids bits out
  change (machine y).halt (execute (machine y) j (.preparing (.load 0 0 t))) = false at e
  change MenuAnswer.run t y j = none
  unfold MenuAnswer.run
  split
  · rename_i eq
    rw [eq] at e
    contradiction
  · rfl

theorem exceeds (c q n : Nat) :
    ∃ x : GameInput, x.game.transitionCount = q+1 ∧ x.formula.decode.nodeCount = n+1 ∧
      MenuVolume.active (dense x) = 0 ∧
      ∀ (t : MenuBanks.Table) (u : IndexKernel.Input) (ids bits out : IndexMemory.Bank)
        (j : Nat), j ≤ c*x.game.transitionCount*x.formula.decode.nodeCount →
          MenuAnswer.run t (input x u ids bits out) j = none := by
  let k := c*(n+1)
  refine ⟨loops k q n,profiles ..,length (k+1) n,noActive ..,?_⟩
  intro t u ids bits out j h
  apply timeout
  rw [profiles,show (loops k q n).formula.decode.nodeCount = n+1 from length (k+1) n,
    Nat.mul_right_comm,Nat.mul_comm _ (q+1)] at h
  change j ≤ (q+1)*k at h
  have b := (MenuSetup.bounds (dense (loops k q n))).1
  change (q+1)*(4*(k+1)+6)+1 ≤ _ at b
  have a := Nat.mul_le_mul_left (q+1) (show k ≤ 4*(k+1)+6 by omega)
  omega

end ATL.Complexity.MenuSeparation
