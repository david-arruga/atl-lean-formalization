import ATL.Complexity.NextDriverPath

/-! Inspect the result of a bounded run. Any adequate external clock
suffices. The input itself carries no game-dependent fuel parameter. -/
namespace ATL.Complexity.NextAnswer
open Encoding EndpointDirectory SharedTable WordPath
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "D" => pack (spec x)
variable (u : IndexKernel.Input)
open NextDriver IndexMemory
variable (ids bits out : Bank) (f : InputFormula x.players.val x.atoms.val)
local notation "N" => f.decode.nodeCount
local notation "Y" => NextDriver.Input.mk (dense x) (RegionRoot.code f) u ids bits out
local notation "Bound" => NextScheduler.bound K Q M f.decode.nodeCount
open NextDriverPath

def run {k q p : Nat} (y : NextDriver.Input k q p) (clock : Nat) : Option Bank :=
  match execute (machine y) clock (.preparing DenseTrace.start) with
  | .projecting ⟨.done,_,m⟩ => some m.tmp
  | _ => none

theorem first :
    ∃ n ≤ budget K Q M N, (machine Y).halt
      (iterate (machine Y).tick n (.preparing DenseTrace.start)) = true ∧
        ∀ j, j < n → (machine Y).halt
          (iterate (machine Y).tick j (.preparing DenseTrace.start)) = false := by
  obtain ⟨n,k,z,p,h,_⟩ := path x u ids bits out f
  exact ⟨n,k,by rw [result p]; exact h,WordPath.first p⟩

theorem agree (clock : Nat) (room : budget K Q M N ≤ clock) :
    ∃ w, run Y clock = some w ∧
      (∀ i : Fin Q, w i.val = (RegionEval.eval x f).bits[i.val].toNat) ∧
      ∀ j, Q ≤ j → w j = out j := by
  obtain ⟨_,l,z,p,h,_,_,w,eq,e,o⟩ := path x u ids bits out f
  rw [SparseEval.agree] at e
  exact ⟨w,by rw [run,stops p h (Nat.le_trans l room),eq]; rfl,e,o⟩

theorem semantic (clock : Nat) (room : budget K Q M N ≤ clock) (s : Fin Q) :
    (run Y clock).map (fun w => w s.val) = some 1 ↔ x.game.toModel.Satisfies f.decode s := by
  obtain ⟨w,h,e,_⟩ := agree x u ids bits out f clock room
  rw [h,Option.map_some,Option.some.injEq,e,← RegionEval.semantic x f s]
  change (RegionEval.eval x f).bits[s.val].toNat = 1 ↔ (RegionEval.eval x f).bits[s.val] = true
  cases (RegionEval.eval x f).bits[s.val] <;> decide

end ATL.Complexity.NextAnswer
