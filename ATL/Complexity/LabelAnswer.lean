import ATL.Complexity.LabelTime

/-! The previous clocks suffice under the supplied row-major label
contract. The memory assumption is independent of the formula. -/
namespace ATL.Complexity.LabelAnswer
open Encoding SharedTable WordPath PathEmbedding IndexMemory LabelTree
open TreeDriver (Entry)
open TreePath (Ready allowance)
open PrefixImage (Image)
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "P" => x.atoms.val
variable (e : Entry) (u : IndexKernel.Input) (labels ids bits out : Bank)
  (f : InputFormula x.players.val x.atoms.val) (old : Image)
local notation "N" => f.decode.nodeCount
local notation "D" => Data.mk labels (dense x) u ids bits out
local notation "Y" => TreeDriver.Data.mk (dense x) u ids bits out
local notation "B" => LabelSchedule.limit K Q P M f.decode.nodeCount
local notation "L" => FetchMachine.limit K Q P M f.decode.nodeCount
local notation "C" => PrefixBuildTrace.cost (Instructions.code f)
local notation "extra" => 2*Q*TreeCost.atoms (Instructions.code f)
variable (lab : LabelBank.Holds (spec x).labels labels)
include lab

theorem agree (h : Ready x e) (clock : Nat) (room : C+1+allowance K Q M N e ≤ clock) :
    ∃ w, run D e old f clock = some w ∧
      (∀ i : Fin Q, w i.val = (RegionEval.eval x f).bits[i.val].toNat) ∧
      ∀ j, Q ≤ j → w j = out j := by
  obtain ⟨n,k,b,g,v,w,_,p,l,o⟩ := LabelTime.paired x e u labels ids bits out f old lab h
  rw [SparseEval.agree] at l
  exact ⟨w,by rw [run,stops p rfl (Nat.le_trans k room)]; rfl,l,o⟩

theorem semantic (h : Ready x e) (clock : Nat) (room : C+1+allowance K Q M N e ≤ clock)
    (s : Fin Q) :
    (run D e old f clock).map (fun w => w s.val) = some 1 ↔
      x.game.toModel.Satisfies f.decode s := by
  obtain ⟨w,r,a,_⟩ := agree x e u labels ids bits out f old lab h clock room
  rw [r,Option.map_some,Option.some.injEq,a,← RegionEval.semantic x f s]
  change (RegionEval.eval x f).bits[s.val].toNat = 1 ↔ (RegionEval.eval x f).bits[s.val] = true
  cases (RegionEval.eval x f).bits[s.val] <;> decide

theorem denseAnswer (t : MenuBanks.Table) (s : Fin Q) :
    let clock := 4*f.payloadBits (indexWidth P)+2+4*(Q*K)+485*M*N
    (run D (.dense t) old f clock).map (fun w => w s.val) = some 1 ↔
      x.game.toModel.Satisfies f.decode s := by
  apply semantic x (.dense t) u labels ids bits out f old lab trivial
  have := TreeCost.upper f
  have := FetchDense.upper x f
  rw [allowance]
  omega

theorem all (t : MenuBanks.Table) :
    ∃ c, MenuCache.build (dense x) t = some c ∧ c.volume = M ∧
      ∀ (a : IndexKernel.Input) (i j o : Bank) (z : Image) (g : InputFormula K P) (s : Fin Q),
        let clock := 4*g.payloadBits (indexWidth P)+2+477*c.volume*g.decode.nodeCount
        (run ⟨labels,dense x,a,i,j,o⟩ (.prepared c) z g clock).map (fun w => w s.val) = some 1 ↔
          x.game.toModel.Satisfies g.decode s := by
  obtain ⟨c,r,h⟩ := MenuCache.built x t
  refine ⟨c,r,h.1,?_⟩
  intro a i j o z g s
  apply semantic x (.prepared c) a labels i j o g z lab h
  have := TreeCost.upper g
  have := FetchAnswer.upper x g
  rw [allowance,h.1]
  omega

end ATL.Complexity.LabelAnswer
