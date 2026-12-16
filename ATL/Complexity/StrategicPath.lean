import ATL.Complexity.EvalPipeline

/-! Composition for all six constructors. Writer and setup ticks
remain blocks. The word programs include all three graph branches. -/
namespace ATL.Complexity.StrategicPath
open Encoding EndpointDirectory SharedTable WordPath
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "D" => pack (spec x)
variable (u : IndexKernel.Input)
open EvalPipeline IndexMemory
variable (ids bits out : Bank) (f : InputFormula x.players.val x.atoms.val)
local notation "N" => f.decode.nodeCount
local notation "Y" => NextDriver.Input.mk (dense x) (RegionRoot.code f) u ids bits out
local notation "Bound" => NextScheduler.bound K Q M f.decode.nodeCount
open PathEmbedding

def budget (k q m n : Nat) := q*k+7*q+8+(298*m+62)*n

theorem path :
    ∃ n ≤ budget K Q M N, ∃ z, Path (machine strategic Y) (Bound) (.preparing DenseTrace.start) n z ∧
      (machine strategic Y).halt z = true ∧
      ∃ (g : WordISA.File) (v : RegionBank.Mem) (w : Bank),
        z = .projecting ⟨.done,g,RootCopy.memory v w⟩ ∧
        (∀ i : Fin Q, w i.val = (SparseEval.eval x f)[i.val].toNat) ∧
        ∀ j, Q ≤ j → w j = out j := by
  have sm := DenseArena.states x.game
  have low : Q ≤ Bound := by unfold NextScheduler.bound; omega
  have up : NextScheduler.bound K Q M (RegionRoot.code f).size ≤ Bound := by
    rw [RegionRoot.length]; exact Nat.le_refl _
  have p := liftPath (setup strategic Y (b := M+K) (by unfold NextScheduler.bound; omega) low)
    (DenseSetup.path x)
  obtain ⟨n,k,v,t,h,bitsOk⟩ := StrategicRoot.path x u ids bits f
  have t' : Path (StrategicScheduler.machine D M u (RegionRoot.code f))
      (NextScheduler.bound K Q M (RegionRoot.code f).size)
      (.fetch (RegionRoot.init ids bits)) n (.done ⟨N,v⟩) := by
    rw [RegionRoot.length]; exact t
  have r := liftPath (schedule strategic Y D M up) t'
  obtain ⟨g,w,c,e,o⟩ := RootProjection.path Q v out h bitsOk
    (B := Bound) (by unfold NextScheduler.bound; omega)
  have last := liftPath (projection strategic Y) c
  refine ⟨Q*(K+2)+1+(n+(5*Q+4+1)+1),?_,_,join p
    (.step rfl ⟨low,by intro l; contradiction⟩ ?_),?_,g,v,w,rfl,e,o⟩
  · unfold budget
    unfold StrategicRoot.fuel at k
    rw [Nat.mul_add]
    omega
  · have eq : enter strategic Y (.done ⟨(D).dirs.toArray,M⟩) =
        .evaluating D M (.fetch (RegionRoot.init ids bits)) := by
      rw [enter,dif_pos (by simp)]
      rfl
    change Path _ _ (enter strategic Y (.done ⟨(D).dirs.toArray,M⟩)) _ _
    rw [eq]
    exact join r (.step rfl ⟨up,by intro l; contradiction⟩ last)
  · rfl

end ATL.Complexity.StrategicPath
