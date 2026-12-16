import ATL.Complexity.LabelTree

namespace ATL.Complexity.LabelSuffix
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

theorem paths (h : Ready x e) (b : Image) (r : PrefixImage.Represents b f) :
    ∃ n, n+extra ≤ allowance K Q M N e ∧
      ∃ (g : WordISA.File) (v : RegionBank.Mem) (w : Bank),
      Path (FetchDriver.machine (TreeDriver.input Y b)) (L) (TreeDriver.launch Y e b) n
        (.projecting ⟨.done,g,RootCopy.memory v w⟩) ∧
      Path (LabelDriver.machine (input D b)) (B) (launch D e b) (n+extra)
        (.projecting ⟨.done,g,RootCopy.memory v w⟩) ∧
      (∀ i : Fin Q, w i.val = (SparseEval.eval x f)[i.val].toNat) ∧
      ∀ j, Q ≤ j → w j = out j := by
  have len := r.1.trans (Instructions.code_length f)
  cases e with
  | prepared c =>
    have a := LabelQuery.paired x u b labels ids bits out f c h r lab
    rw [len] at a
    exact a
  | dense t =>
    let c : MenuCache.Cache := ⟨MenuController.prepared (dense x) t Q,M⟩
    have ok : MenuCache.Valid x c := ⟨rfl,MenuPorts.ready t x⟩
    obtain ⟨n,k,g,v,w,p,a,l,o⟩ := LabelQuery.paired x u b labels ids bits out f c ok r lab
    rw [len] at p a
    have sm := DenseArena.states x.game
    have small : M+K ≤ L := by unfold FetchMachine.limit NextScheduler.bound; omega
    have low : Q ≤ L := by omega
    have big : L ≤ B := Nat.le_add_right ..
    have y := liftPath (FetchDriver.setup (TreeDriver.input Y b) small low) (MenuSetup.path x t)
    have z := liftPath (LabelDriver.setup (input D b) (Nat.le_trans small big)
      (Nat.le_trans low big)) (MenuSetup.path x t)
    refine ⟨MenuSetup.time (dense x)+(n+1),?_,g,v,w,
      join y (.step rfl ⟨low,by intro j; contradiction⟩ p),?_,l,o⟩
    · have h' := MenuVolume.bound x
      unfold FetchQuery.budget at k
      rw [MenuVolume.exactTime,allowance,FetchDense.budget,Nat.mul_add Q,Nat.mul_left_comm Q 4]
      omega
    · rw [show MenuSetup.time (dense x)+(n+1)+extra =
        MenuSetup.time (dense x)+(n+extra+1) by omega]
      exact join z (.step rfl ⟨Nat.le_trans low big,by intro j; contradiction⟩ a)

end ATL.Complexity.LabelSuffix
