import ATL.Complexity.StrategicExpansion

/-! All constructors reach the same final stack as the reference
schedule. The allowance includes both calls and all returns. -/
namespace ATL.Complexity.StrategicRoot
open Encoding EndpointDirectory SharedTable WordPath
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "D" => pack (spec x)
variable (u : IndexKernel.Input)
open StrategicScheduler
open Instructions (Op)
variable (ids bits : IndexMemory.Bank)
variable {k q p : Nat}

def fuel (m N : Nat) := (298*m+62)*N+1

variable (f : InputFormula x.players.val x.atoms.val)
local notation "O" => RegionRoot.code f
local notation "A" => machine D M u (RegionRoot.code f)
local notation "N" => f.decode.nodeCount
local notation "B" => NextScheduler.bound K Q M f.decode.nodeCount

theorem path :
    ∃ n ≤ fuel M N, ∃ w,
      Path A (B) (.fetch (RegionRoot.init ids bits)) n (.done ⟨N,w⟩) ∧
      RegionStack.Holds w (N) [SparseEval.eval x f] ∧ RegionHistory.Bits Q ⟨N,w⟩ := by
  obtain ⟨w,p,h⟩ := RegionRoot.path u ids bits x f
  have len := RegionRoot.length f
  have r : Path (RegionProgram.machine D M u O) ((O).size*Q+(O).size)
      (RegionRoot.init ids bits) (N) ⟨N,w⟩ := by rw [len]; exact p
  obtain ⟨n,k,t⟩ := StrategicExpansion.path x u O r (RegionHistory.initial _ _)
  rw [len] at t
  refine ⟨n+1,by unfold fuel; omega,w,join t ?_,h,RegionHistory.preserved _ _ _ _ p (RegionHistory.initial _ _)⟩
  have no : ¬ (N) < (O).size := by rw [len]; omega
  refine .step rfl ⟨Nat.le_of_eq len.symm,?_,fun l => False.elim (no l)⟩ ?_
  · unfold NextScheduler.bound
    rw [len]
    omega
  · simp only [machine,tick,dif_neg no]
    exact .refl _

end ATL.Complexity.StrategicRoot
