import ATL.Complexity.LabelSuffix

/-! Compare the two tree drivers including compilation, menu
preparation when requested, and projection. -/
namespace ATL.Complexity.LabelTime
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

theorem paired (h : Ready x e) :
    ∃ n, n+extra ≤ C+1+allowance K Q M N e ∧
      ∃ (b : Image) (g : WordISA.File) (v : RegionBank.Mem) (w : Bank),
      Path (TreeDriver.machine Y e) (L) (.building (TreeCompile.initial old f)) n
        (.evaluating b (.projecting ⟨.done,g,RootCopy.memory v w⟩)) ∧
      Path (machine D e) (B) (.building (TreeCompile.initial old f)) (n+extra)
        (.evaluating b (.projecting ⟨.done,g,RootCopy.memory v w⟩)) ∧
      (∀ i : Fin Q, w i.val = (SparseEval.eval x f)[i.val].toNat) ∧
      ∀ j, Q ≤ j → w j = out j := by
  have low : (N)+K+P+5 ≤ L := by unfold FetchMachine.limit NextScheduler.bound; omega
  have big : L ≤ B := Nat.le_add_right ..
  have a := liftPath (compiler D e (Nat.le_trans low big)) (TreeCompile.path old f)
  have y := liftPath (TreeDriver.compiler Y e low) (TreeCompile.path old f)
  have r := (PrefixCompile.complete old f).2.2.2.1
  obtain ⟨n,k,g,v,w,p,z,l,o⟩ := LabelSuffix.paths x e u labels ids bits out f lab h _ r
  have sz : (PrefixAppend.emit (PrefixCompile.reset old) (Instructions.code f)).size ≤ L := by
    rw [r.1,Instructions.code_length]; omega
  refine ⟨C+(n+1),by omega,_,g,v,w,join y (.step rfl sz
    (liftPath (TreeDriver.evaluation Y e _ (Nat.le_refl _)) p)),?_,l,o⟩
  rw [show C+(n+1)+extra = C+(n+extra+1) by omega]
  exact join a (.step rfl (Nat.le_trans sz big) (liftPath (evaluation D e _ (Nat.le_refl _)) z))

theorem difference (h : Ready x e) :
    ∃ n, MenuClock.First (TreeDriver.machine Y e) (.building (TreeCompile.initial old f)) n ∧
      MenuClock.First (machine D e) (.building (TreeCompile.initial old f)) (n+extra) := by
  obtain ⟨n,_,_,_,_,_,p,r,_⟩ := paired x e u labels ids bits out f old lab h
  exact ⟨n,MenuClock.of_path p rfl,MenuClock.of_path r rfl⟩

end ATL.Complexity.LabelTime
