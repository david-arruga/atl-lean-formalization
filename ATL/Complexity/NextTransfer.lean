import ATL.Complexity.NextScheduler

/-! Writer return and CPU return each take one additional tick.
The scheduler receives the exact stack postcondition. -/
namespace ATL.Complexity.NextTransfer
open Encoding EndpointDirectory SharedTable WordPath
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "D" => pack (spec x)
variable (u : IndexKernel.Input)
open NextScheduler PathEmbedding
open Instructions (Op)
variable (os : Array (Op x.players.val x.atoms.val))
local notation "A" => machine D M u os
local notation "B" => bound K Q M os.size

theorem transfer (s : RegionProgram.State) (c : Vector Bool K)
    (live : NextInterface.Live Q s os.size) :
    ∃ n ≤ 148*M+21, Path A (B)
      (.writing s c (.load 0 Q ⟨u,M⟩)) n
      (.fetch (resume s (RegionInstruction.step D M u s.row s.mem (.next c)))) := by
  let z := EndpointWriter.run D (SparseEval.read c) (fun _ => true) M u
  let a := NextInterface.args Q M z s
  let y := NextExecution.run a (NextInterface.memory z s WordRegion.blank WordRegion.zero)
  obtain ⟨⟨b,h,p⟩,stop,out⟩ :=
    NextDispatch.dispatch x u s c WordRegion.blank WordRegion.zero live
  have inside : Path A (B) (.running s z (launch s z)) b (.running s z y) :=
    liftPath (cpu D M u os s z live.row) p
  have endStep : Path A (B) (.running s z y) 1
      (.fetch (resume s (RegionInstruction.step D M u s.row s.mem (.next c)))) := by
    refine .step rfl ⟨by unfold bound NextInterface.limit; omega,live.row,?_⟩ ?_
    · intro l
      rw [show (NextCode.cpu a).halt y = true from stop] at l
      contradiction
    · have eq : (A).tick (.running s z y) =
          .fetch (resume s (NextInterface.invoke Q M z s WordRegion.blank WordRegion.zero)) := by
        simp only [machine,tick,show (NextCode.cpu (NextInterface.args Q M z s)).halt y = true
          from stop,if_true]
        rfl
      rw [eq,← out]
      exact .refl _
  obtain ⟨n,k,t⟩ := EndpointWriter.path x (SparseEval.read c) (fun _ => true) u
  have w := liftPath (emit D M u os s c) t
  refine ⟨n+(b+1+1),by omega,join w (.step rfl ⟨by unfold bound; omega,by simp [writer,EndpointMachine.writer]⟩ ?_)⟩
  have e := join inside endStep
  unfold z at e
  rw [EndpointWriter.result] at e
  exact e

end ATL.Complexity.NextTransfer
