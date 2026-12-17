import ATL.Complexity.SATAdapterBridge

/-! Plug the restoring guard programs into the existing matrix scan.
The saved workspace is independent of the current candidate child. -/
namespace ATL.Complexity.SATAdapterPorts
open Encoding SATAdapterBridge SATMatrixTape SATProfileStrip SATSlotCoverage
open TypeElimination.Voting DecisionLink

def programs : SATMatrixNode.Programs := fun _ sign =>
  ⟨_,SATAdapterCodec.lift guardView (SATAdapterGuard.machine sign).2⟩

variable (x : FormulaInput) (k : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "m" => List.length (slots x.tree)
local notation "ds" => code (m+m) x.players k
local notation "workspace" => SATProfileBuild.output x.players (m+m) k

def store := SATAdapterBridge.saved workspace

theorem implements (pos : 0 < x.players) (a b : SATCanvas.Ink) :
    SATMatrixNode.Implements (store x k) x a b programs
      (SATProfileGuard.guards x ds) (SATAdapterGuard.cost B) := by
  intro g i hit sign
  obtain ⟨t,le,p⟩ := SATAdapterGuard.active x a b k pos g i hit sign
  have z := SATAdapterCodec.call guardView (contextTape workspace) p
  rw [guard_board] at z
  have e : store x k =
      SATAdapterCodec.joinTape guardData (contextTape workspace) (SATAdapterGuard.profile x k) :=
    SATAdapterBridge.output x.players (m+m) k
  rw [← e] at z
  exact ⟨_,le,z⟩

theorem ready (pos : 0 < x.players) (v p d : Word) :
    SATMatrixScan.Ready x v (store x k) p d programs
      (SATProfileGuard.guards x ds) (SATAdapterGuard.cost B) :=
  fun _ _ _ _ => implements x k pos _ _

end ATL.Complexity.SATAdapterPorts
