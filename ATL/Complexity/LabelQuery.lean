import ATL.Complexity.LabelRoot

/-! Exact time difference through projection. The new label path
remains below the existing worst-case allowance for a graph call. -/
namespace ATL.Complexity.LabelQuery
open Encoding PrefixImage SharedTable WordPath IndexMemory EndpointDirectory
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "P" => x.atoms.val
local notation "D" => pack (spec x)
variable (t : MenuBanks.Table) (u : IndexKernel.Input) (b : Image) (labels ids bits out : Bank)
  (f : InputFormula x.players.val x.atoms.val)
local notation "A" => LabelSchedule.machine (dense x) t M u b labels
local notation "B" => LabelSchedule.limit K Q P M b.size
local notation "R" => FetchMachine.machine (dense x) t M u b
local notation "L" => FetchMachine.limit K Q P M b.size
local notation "O" => RegionRoot.code f
local notation "N" => f.decode.nodeCount
local notation "extra" => 2*Q*TreeCost.atoms (Instructions.code f)
open PathEmbedding LabelDriver
variable (c : MenuCache.Cache)
local notation "X" => Input.mk labels (dense x) b u ids bits out
local notation "Y" => FetchDriver.Input.mk (dense x) b u ids bits out

theorem paired (ok : MenuCache.Valid x c) (rep : Represents b f)
    (h : LabelBank.Holds (spec x).labels labels) :
    ∃ n, n+extra ≤ FetchQuery.budget Q M N ∧
      ∃ (g : WordISA.File) (v : RegionBank.Mem) (w : Bank),
      Path (FetchDriver.machine Y) (L) (FetchDriver.enter Y c) n
        (.projecting ⟨.done,g,RootCopy.memory v w⟩) ∧
      Path (machine X) (B) (enter X c) (n+extra)
        (.projecting ⟨.done,g,RootCopy.memory v w⟩) ∧
      (∀ i : Fin Q, w i.val = (SparseEval.eval x f)[i.val].toNat) ∧
      ∀ j, Q ≤ j → w j = out j := by
  obtain ⟨t,m⟩ := c
  have eq : m = M := ok.1
  subst m
  have sm := DenseArena.states x.game
  have len := rep.1.trans (Instructions.code_length f)
  obtain ⟨n,k,r,prior,now,st,bitsOk⟩ := LabelRoot.paired x t u b labels ids bits f ok.2 rep h
  have a := liftPath (schedule X ⟨t,M⟩) now
  have y := liftPath (FetchDriver.schedule Y ⟨t,M⟩) prior
  obtain ⟨g,w,p,l,o⟩ := RootProjection.path Q r out st bitsOk
    (show N*Q+N+1 ≤ L by unfold FetchMachine.limit NextScheduler.bound; rw [len]; omega)
  have last := liftPath (projection X (show L ≤ B from Nat.le_add_right ..)) p
  have old := liftPath (FetchDriver.projection Y (Nat.le_refl _)) p
  refine ⟨n+(5*Q+4+1),by unfold FetchQuery.budget; omega,g,r,w,
    join y (.step rfl ⟨Nat.le_refl _,by intro z; contradiction⟩ old),?_,l,o⟩
  rw [show n+(5*Q+4+1)+extra = n+extra+(5*Q+4+1) by omega]
  exact join a (.step rfl ⟨Nat.le_refl _,by intro z; contradiction⟩ last)

theorem difference (ok : MenuCache.Valid x c) (rep : Represents b f)
    (h : LabelBank.Holds (spec x).labels labels) :
    ∃ n, MenuClock.First (FetchDriver.machine Y) (FetchDriver.enter Y c) n ∧
      MenuClock.First (machine X) (enter X c) (n+extra) := by
  obtain ⟨n,_,_,_,_,a,y,_⟩ := paired x u b labels ids bits out f c ok rep h
  exact ⟨n,MenuClock.of_path a rfl,MenuClock.of_path y rfl⟩

end ATL.Complexity.LabelQuery
