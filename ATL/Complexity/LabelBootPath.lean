import ATL.Complexity.LabelBoot

namespace ATL.Complexity.LabelBootPath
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
local notation "B" => LabelSchedule.limit K Q P M f.decode.nodeCount
local notation "C" => PrefixBuildTrace.cost (Instructions.code f)
local notation "extra" => 2*Q*TreeCost.atoms (Instructions.code f)
local notation "init" => LabelConvert.cost Q P + 1
local notation "bank" => LabelBank.view (SharedTable.Dense.labels (dense x)) scratch

theorem paired (h : Ready x e) :
    ∃ n, n+extra ≤ C+1+allowance K Q M N e ∧
      MenuClock.First (TreeDriver.machine D e) (.building (TreeCompile.initial old f)) n ∧
      ∃ (b : Image) (g : WordISA.File) (v : RegionBank.Mem) (w : Bank),
      Path (machine D e old f) (max (LabelPackRow.limit Q P) (B))
        (.converting (.load 0 0 scratch)) (init+(n+extra))
        (.running (bank) (.evaluating b (.projecting ⟨.done,g,RootCopy.memory v w⟩))) ∧
      (∀ i : Fin Q, w i.val = (RegionEval.eval x f).bits[i.val].toNat) ∧
      ∀ j, Q ≤ j → w j = out j := by
  obtain ⟨n,k,b,g,v,w,p,r,l,o⟩ := LabelTime.paired x e u (bank) ids bits out f old
    (LabelBank.viewed _ _) h
  rw [SparseEval.agree] at l
  refine ⟨n,k,MenuClock.of_path p rfl,b,g,v,w,?_,l,o⟩
  have a := liftPath (conversion D e old f (Nat.le_max_left _ (B)))
    (LabelConvert.path (dense x).labels scratch)
  rw [Nat.add_assoc, Nat.add_comm 1]
  refine join a (.step rfl (Nat.le_trans ?_ (Nat.le_max_left _ _)) ?_)
  · unfold LabelPackRow.limit; omega
  · exact liftPath (evaluation D e old f (bank) (Nat.le_max_right _ _)) r

theorem difference (h : Ready x e) :
    ∃ n, MenuClock.First (TreeDriver.machine D e) (.building (TreeCompile.initial old f)) n ∧
      MenuClock.First (machine D e old f) (.converting (.load 0 0 scratch)) (init+(n+extra)) := by
  obtain ⟨n,_,a,_,_,_,_,r,_⟩ := paired x e u scratch ids bits out f old h
  exact ⟨n,a,MenuClock.of_path r rfl⟩

end ATL.Complexity.LabelBootPath
