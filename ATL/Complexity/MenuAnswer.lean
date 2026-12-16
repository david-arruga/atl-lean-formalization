import ATL.Complexity.MenuClock

/-! Any sufficiently large external clock returns a semantic truth
region. Old directory cells are unconstrained. -/
namespace ATL.Complexity.MenuAnswer
open Encoding EndpointDirectory SharedTable WordPath IndexMemory MenuPipeline
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "D" => pack (spec x)
variable (t : MenuBanks.Table) (u : IndexKernel.Input)
variable (ids bits out : Bank) (f : InputFormula x.players.val x.atoms.val)
local notation "N" => f.decode.nodeCount
local notation "Y" => NextDriver.Input.mk (dense x) (RegionRoot.code f) u ids bits out
local notation "Bound" => NextScheduler.bound K Q M f.decode.nodeCount
local notation "A" => machine Y
local notation "Old" => EvalPipeline.machine IndexedPath.indexed Y
local notation "Start" => State.preparing (k := K) (q := Q) (MenuController.State.load 0 0 t)
open MenuClock

def run {k q p : Nat} (t : MenuBanks.Table) (y : NextDriver.Input k q p)
    (clock : Nat) : Option Bank :=
  match execute (machine y) clock (.preparing (.load 0 0 t)) with
  | .projecting ⟨.done,_,m⟩ => some m.tmp
  | _ => none

theorem agree (clock : Nat) (room : budget K Q M N ≤ clock) :
    ∃ w, run t Y clock = some w ∧
      (∀ i : Fin Q, w i.val = (RegionEval.eval x f).bits[i.val].toNat) ∧
      ∀ j, Q ≤ j → w j = out j := by
  obtain ⟨r,l,g,v,w,h,_,e,o⟩ := MenuComparison.coupled x t u ids bits out f
  have b := MenuVolume.bound x
  have cap : MenuSetup.time (dense x)+r ≤ clock := by
    unfold IndexedRoot.fuel at l
    rw [MenuVolume.exactTime,Nat.mul_add Q,Nat.mul_left_comm Q 4]
    unfold budget at room
    omega
  rw [SparseEval.agree] at e
  exact ⟨w,by rw [run,stops h rfl cap]; rfl,e,o⟩

theorem semantic (clock : Nat) (room : budget K Q M N ≤ clock) (s : Fin Q) :
    (run t Y clock).map (fun w => w s.val) = some 1 ↔ x.game.toModel.Satisfies f.decode s := by
  obtain ⟨w,h,e,_⟩ := agree x t u ids bits out f clock room
  rw [h,Option.map_some,Option.some.injEq,e,← RegionEval.semantic x f s]
  change (RegionEval.eval x f).bits[s.val].toNat = 1 ↔ (RegionEval.eval x f).bits[s.val] = true
  cases (RegionEval.eval x f).bits[s.val] <;> decide

theorem fixed (s : Fin Q) :
    (run t Y ((4*K+477)*M*N)).map (fun w => w s.val) = some 1 ↔
      x.game.toModel.Satisfies f.decode s :=
  semantic x t u ids bits out f _ (Nat.le_trans (upper x f).1 (upper x f).2) s

end ATL.Complexity.MenuAnswer
