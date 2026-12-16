import ATL.Complexity.IndexedScheduler
import ATL.Complexity.StrategicTransfer

/-! Discharge the operand obligations from scheduler legality.
The same call and return proof covers X, G and strong U. -/
namespace ATL.Complexity.IndexedTransfer
open Encoding EndpointDirectory SharedTable WordPath
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "D" => pack (spec x)
variable (u : IndexKernel.Input)
open IndexedScheduler PathEmbedding StrategicJob
open Instructions (Op)
variable (os : Array (Op x.players.val x.atoms.val))
local notation "A" => machine D M u os
local notation "B" => NextScheduler.bound K Q M os.size
variable (s : RegionProgram.State) (c : Vector Bool x.players.val) (mode : Mode)
local notation "Z" => EndpointWriter.run D (SparseEval.read c) (guard Q s mode) M u
local notation "I" => StrategicJob.op (p := x.atoms.val) c mode

theorem transfer (lt : s.row < os.size) (depth : s.mem.top ≤ s.row)
    (refs : ∀ j, j < s.mem.top → s.mem.ids j < s.row)
    (bits : RegionHistory.Bits Q s) (ar : RegionInstruction.arity I ≤ s.mem.top) :
    ∃ n ≤ 396*M+61, Path A (B)
      (.writing s c mode (.load 0 Q ⟨u,M⟩ (fun _ => (0,0)))) n
      (.fetch (NextScheduler.resume s (RegionInstruction.step D M u s.row s.mem I))) := by
  obtain ⟨b,h,v,p,stop,out⟩ := StrategicTransfer.job x u os s c mode lt depth refs bits ar
  have inside := liftPath (call D M u os s Z mode lt) p
  have endStep : Path A (B) (.running s Z mode v) 1
      (.fetch (NextScheduler.resume s (RegionInstruction.step D M u s.row s.mem I))) := by
    refine .step rfl ⟨fits _ _ _ _ _,lt,by intro l; rw [stop] at l; contradiction⟩ ?_
    have eq : (A).tick (.running s Z mode v) =
        .fetch (NextScheduler.resume s (output Q M s Z mode v)) := by
      simp only [machine,tick,stop,if_true]
    rw [eq,out]; exact .refl _
  have ready : GuardCode.Ready Q os.size s mode := by
    intro eq
    subst mode
    change 2 ≤ s.mem.top at ar
    exact ⟨lt,depth,by omega,refs _ (by omega),bits⟩
  obtain ⟨n,k,t⟩ := RowTrace.path x (SparseEval.read c) s mode os.size ready u (fun _ => (0,0))
  have w := liftPath (emit D M u os s c mode) t
  refine ⟨n+(b+1+1),by omega,join w (.step rfl
    ⟨by unfold NextScheduler.bound; omega,by intro l; contradiction⟩ ?_)⟩
  have e := join inside endStep
  rw [EndpointWriter.result] at e
  exact e

end ATL.Complexity.IndexedTransfer
