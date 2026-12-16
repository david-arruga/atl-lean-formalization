import ATL.Complexity.MenuPipeline

/-! The two schedules share the exact same suffix duration and end
at identical projection registers, including the untouched output tail. -/
namespace ATL.Complexity.MenuComparison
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
open PathEmbedding

theorem coupled :
    ∃ r ≤ IndexedRoot.fuel M N + (5*Q+4+1)+1, ∃ (g : WordISA.File) (v : RegionBank.Mem) (w : Bank),
      Path A (Bound) Start (MenuSetup.time (dense x)+r)
        (.projecting ⟨.done,g,RootCopy.memory v w⟩) ∧
      Path Old (Bound) (.preparing DenseTrace.start) (Q*(K+2)+1+r)
        (.projecting ⟨.done,g,RootCopy.memory v w⟩) ∧
      (∀ i : Fin Q, w i.val = (SparseEval.eval x f)[i.val].toNat) ∧
      ∀ j, Q ≤ j → w j = out j := by
  have sm := DenseArena.states x.game
  have low : Q ≤ Bound := by unfold NextScheduler.bound; omega
  have up : NextScheduler.bound K Q M (RegionRoot.code f).size ≤ Bound := by
    rw [RegionRoot.length]; exact Nat.le_refl _
  have small : M+K ≤ Bound := by unfold NextScheduler.bound; omega
  have p := liftPath (setup Y small low) (MenuSetup.path x t)
  have old := liftPath (EvalPipeline.setup IndexedPath.indexed Y small low) (DenseSetup.path x)
  obtain ⟨n,k,v,h,ok,bitsOk⟩ := IndexedRoot.path x u ids bits f
  have h' : Path (IndexedScheduler.machine D M u (RegionRoot.code f))
      (NextScheduler.bound K Q M (RegionRoot.code f).size)
      (.fetch (RegionRoot.init ids bits)) n (.done ⟨N,v⟩) := by
    rw [RegionRoot.length]; exact h
  have matchData := MenuPorts.ready t x
  have a := liftPath (schedule Y _ D M matchData up) h'
  have b := liftPath (EvalPipeline.schedule IndexedPath.indexed Y D M up) h'
  obtain ⟨g,w,c,e,o⟩ := RootProjection.path Q v out ok bitsOk
    (B := Bound) (by unfold NextScheduler.bound; omega)
  refine ⟨n+(5*Q+4+1)+1,by omega,g,v,w,join p
    (.step rfl ⟨low,by intro l; contradiction⟩ ?_),join old
    (.step rfl ⟨low,by intro l; contradiction⟩ ?_),e,o⟩
  · exact join a (.step rfl ⟨up,D,matchData,by intro _ l; contradiction⟩
      (liftPath (projection Y) c))
  · have eq : EvalPipeline.enter IndexedPath.indexed Y (.done ⟨(D).dirs.toArray,M⟩) =
        .evaluating D M (.fetch (RegionRoot.init ids bits)) := by
      rw [EvalPipeline.enter,dif_pos (by simp)]
      rfl
    change Path _ _ (EvalPipeline.enter IndexedPath.indexed Y (.done ⟨(D).dirs.toArray,M⟩)) _ _
    rw [eq]
    exact join b (.step rfl ⟨up,by intro l; contradiction⟩
      (liftPath (EvalPipeline.projection IndexedPath.indexed Y) c))

end ATL.Complexity.MenuComparison
