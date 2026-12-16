import ATL.Complexity.FetchDriver

/-! Pair the two prepared queries on the same initial storage.
The new fetch costs exactly six extra ticks per node and two at exit. -/
namespace ATL.Complexity.FetchQuery
open Encoding EndpointDirectory SharedTable WordPath PathEmbedding IndexMemory FetchDriver
open PrefixImage (Image Represents)
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "P" => x.atoms.val
local notation "D" => pack (spec x)
variable (c : MenuCache.Cache) (d : Dense x.players.val x.states.val x.atoms.val)
  (u : IndexKernel.Input) (ids bits out : Bank) (f : InputFormula x.players.val x.atoms.val) (b : Image)
local notation "N" => f.decode.nodeCount
local notation "O" => RegionRoot.code f
local notation "X" => Input.mk d b u ids bits out
local notation "Y" => NextDriver.Input.mk d (RegionRoot.code f) u ids bits out
local notation "Bound" => FetchMachine.limit K Q P M b.size
local notation "Old" => NextScheduler.bound K Q M f.decode.nodeCount

def budget (q m n : Nat) := (396*m+68)*n+5*q+8

theorem coupled (ok : MenuCache.Valid x c) (labels : d.labels = (dense x).labels)
    (targets : d.targets = (dense x).targets) (h : Represents b f) :
    ∃ n ≤ MenuQuery.budget Q M N, ∃ (g : WordISA.File) (v : RegionBank.Mem) (w : Bank),
      Path (machine X) (Bound) (enter X c) (n+6*N+2)
        (.projecting ⟨.done,g,RootCopy.memory v w⟩) ∧
      Path (MenuPipeline.machine Y) (Old) (MenuQuery.init c Y) n
        (.projecting ⟨.done,g,RootCopy.memory v w⟩) ∧
      (∀ i : Fin Q, w i.val = (SparseEval.eval x f)[i.val].toNat) ∧
      ∀ j, Q ≤ j → w j = out j := by
  obtain ⟨rows,volume⟩ := c
  have vol : volume = M := ok.1
  subst volume
  have fit := MenuCache.reusable x ok d labels targets
  have e := PrefixImage.matches_code h
  have len := RegionRoot.length f
  have up : NextScheduler.bound K Q M (O).size ≤ Old := by rw [len]; exact Nat.le_refl _
  have cap : Old ≤ Bound := by rw [FetchMachine.limit,e.1,len]; omega
  have sm := DenseArena.states x.game
  obtain ⟨r,k,v,p,st,bitsOk⟩ := IndexedRoot.path x u ids bits f
  have p' : Path (IndexedScheduler.machine D M u O)
      (NextScheduler.bound K Q M (O).size)
      (.fetch (RegionRoot.init ids bits)) r (.done ⟨N,v⟩) := by
    rw [len]; exact p
  have old := liftPath (MenuPipeline.schedule Y rows D M fit up) p'
  obtain ⟨j,new,eq⟩ := FetchTrace.path d rows M u b D O fit e p'
  simp only [FetchTrace.credit,RegionRoot.init,Nat.mul_zero,Nat.add_zero] at eq
  have a := liftPath (schedule X ⟨rows,M⟩) new
  obtain ⟨g,w,y,l,o⟩ := RootProjection.path Q v out st bitsOk
    (B := Old) (by unfold NextScheduler.bound; omega)
  refine ⟨r+(5*Q+4+1),?_,g,v,w,?_,?_,l,o⟩
  · unfold MenuQuery.budget
    unfold IndexedRoot.fuel at k
    omega
  · rw [show r+(5*Q+4+1)+6*N+2 = j+(5*Q+4+1) by omega]
    exact join a (.step rfl ⟨Nat.le_refl _,by intro z; contradiction⟩
      (liftPath (projection X cap) y))
  · exact join old (.step rfl ⟨up,D,fit,by intro _ z; contradiction⟩
      (liftPath (MenuPipeline.projection Y) y))

end ATL.Complexity.FetchQuery
