import ATL.Complexity.LabelDriver

namespace ATL.Complexity.LabelRoot
open Encoding PrefixImage SharedTable WordPath IndexMemory EndpointDirectory
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "P" => x.atoms.val
local notation "D" => pack (spec x)
variable (t : MenuBanks.Table) (u : IndexKernel.Input) (b : Image) (labels ids bits : Bank)
  (f : InputFormula x.players.val x.atoms.val)
local notation "A" => LabelSchedule.machine (dense x) t M u b labels
local notation "B" => LabelSchedule.limit K Q P M b.size
local notation "R" => FetchMachine.machine (dense x) t M u b
local notation "L" => FetchMachine.limit K Q P M b.size
local notation "O" => RegionRoot.code f
local notation "N" => f.decode.nodeCount
local notation "extra" => 2*Q*TreeCost.atoms (Instructions.code f)

theorem paired (fit : MenuPorts.Matches (dense x) t D) (rep : Represents b f)
    (h : LabelBank.Holds (spec x).labels labels) :
    ∃ n, n+extra ≤ (396*M+68)*N+3 ∧ ∃ w,
      Path R (L) (.fetch (RegionRoot.init ids bits)) n (.done ⟨N,w⟩) ∧
      Path A (B) (.base (.fetch (RegionRoot.init ids bits))) (n+extra) (.base (.done ⟨N,w⟩)) ∧
      RegionStack.Holds w (N) [SparseEval.eval x f] ∧ RegionHistory.Bits Q ⟨N,w⟩ := by
  obtain ⟨w,p,g⟩ := RegionRoot.path u ids bits x f
  have len := RegionRoot.length f
  have e := matches_code rep
  have r : Path (RegionProgram.machine D M u O) ((O).size*Q+(O).size)
      (RegionRoot.init ids bits) (N) ⟨N,w⟩ := by rw [len]; exact p
  obtain ⟨n,k,prior,now⟩ := LabelCount.path x t u b labels O fit e h r len.symm
    (RegionHistory.initial _ _)
  simp only [RegionRoot.init,LabelCount.total] at k prior now
  have ok : (IndexedScheduler.machine D M u O).legal
      (NextScheduler.bound K Q M (O).size) (.fetch ⟨N,w⟩) := by
    refine ⟨Nat.le_of_eq len.symm,?_,?_⟩
    · unfold NextScheduler.bound; omega
    · dsimp only; omega
  have old := FetchStep.fetch (dense x) t M u b D O fit e ⟨N,w⟩ ok
  have last := LabelFetch.exit (dense x) t M u b labels D O fit e ⟨N,w⟩ ok len.symm
  have stop : ¬ (N) < (O).size := by omega
  simp only [IndexedScheduler.machine,IndexedScheduler.tick,stop,FetchControl.encode] at old
  refine ⟨n+3,by omega,w,join prior old,?_,g,RegionHistory.preserved _ _ _ _ p (RegionHistory.initial _ _)⟩
  rw [show n+3+extra = n+extra+3 by omega]
  exact join now last

end ATL.Complexity.LabelRoot
