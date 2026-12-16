import ATL.Complexity.LabelBootPath

/-! A dense query may start with arbitrary label scratch. -/
namespace ATL.Complexity.LabelBootAnswer
open Encoding SharedTable WordPath PathEmbedding IndexMemory LabelBoot
open TreeDriver (Entry)
open TreePath (Ready allowance)
open PrefixImage (Image)
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "P" => x.atoms.val
variable (e : Entry) (u : IndexKernel.Input) (scratch ids bits out : Bank)
  (f : InputFormula x.players.val x.atoms.val) (old : Image)
local notation "N" => f.decode.nodeCount
local notation "D" => TreeDriver.Data.mk (dense x) u ids bits out
local notation "C" => PrefixBuildTrace.cost (Instructions.code f)
local notation "init" => LabelConvert.cost Q P + 1

theorem semantic (h : Ready x e) (clock : Nat) (room : init+(C+1+allowance K Q M N e) ≤ clock)
    (s : Fin Q) :
    (run D e old f scratch clock).map (fun w => w s.val) = some 1 ↔
      x.game.toModel.Satisfies f.decode s := by
  obtain ⟨n,k,_,b,g,v,w,r,l,_⟩ := LabelBootPath.paired x e u scratch ids bits out f old h
  rw [run,stops r rfl (Nat.le_trans (Nat.add_le_add_left k _) room),← RegionEval.semantic x f s]
  change some (w s.val) = some 1 ↔ (RegionEval.eval x f).bits[s.val] = true
  rw [l s]
  cases (RegionEval.eval x f).bits[s.val] <;> decide

theorem denseAnswer (t : MenuBanks.Table) (s : Fin Q) :
    let clock := 5*(Q*P)+3*Q+4*f.payloadBits (indexWidth P)+4+4*(Q*K)+485*M*N
    (run D (.dense t) old f scratch clock).map (fun w => w s.val) = some 1 ↔
      x.game.toModel.Satisfies f.decode s := by
  apply semantic x (.dense t) u scratch ids bits out f old trivial
  have := TreeCost.upper f
  have := FetchDense.upper x f
  rw [allowance,LabelConvert.cost,Nat.mul_add Q (5*P),← Nat.mul_assoc Q 5,
      Nat.mul_comm Q 5,Nat.mul_assoc 5,Nat.mul_comm Q 3]
  omega

end ATL.Complexity.LabelBootAnswer
