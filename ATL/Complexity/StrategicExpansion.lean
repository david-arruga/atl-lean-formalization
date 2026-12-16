import ATL.Complexity.StrategicTransfer

/-! Simulate the original stack program with actual calls to the
three strategic machines. Preserve the full memory at each return. -/
namespace ATL.Complexity.StrategicExpansion
open Encoding EndpointDirectory SharedTable WordPath
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "D" => pack (spec x)
variable (u : IndexKernel.Input)
open StrategicScheduler PathEmbedding StrategicJob
open Instructions (Op)
variable (os : Array (Op x.players.val x.atoms.val))
local notation "A" => machine D M u os
local notation "B" => NextScheduler.bound K Q M os.size
local notation "R" => RegionProgram.machine D M u os
local notation "L" => os.size*Q+os.size

theorem single (s : RegionProgram.State) (bits : RegionHistory.Bits Q s)
    (ok : (R).legal (L) s) :
    ∃ n ≤ 298*M+62, Path A (B) (.fetch s) n (.fetch ((R).tick s)) := by
  have lt : s.row < os.size := ok.1
  have go (o : Op K x.atoms.val) (eq : os[s.row] = o) :
      ∃ n ≤ 298*M+61, Path A (B) (dispatch D M u s o) n
        (.fetch (NextScheduler.resume s (RegionInstruction.step D M u s.row s.mem o))) := by
    have ar := ok.2.2.2.1 lt
    rw [eq] at ar
    have tr := fun c mode => StrategicTransfer.transfer x u os s c mode
      lt ok.2.2.1 ok.2.2.2.2 bits
    have localRun (o : Op K x.atoms.val) (e : os[s.row] = o) (sm : BooleanDispatch.localOp o) :
        ∃ n ≤ 298*M+61, Path A (B)
          (.point s (BooleanDispatch.kind o) (BooleanReturn.start (BooleanDispatch.memory D s o))) n
          (.fetch (NextScheduler.resume s (RegionInstruction.step D M u s.row s.mem o))) := by
      obtain ⟨d,k,z,p,h,out⟩ := BooleanDispatch.call D s M u os o sm (fun _ => e) ok bits
      have l := DenseArena.states x.game
      have v := liftPath (point D M u os s (BooleanDispatch.kind o) lt) p
      refine ⟨d+1,by omega,join v (.step rfl
        ⟨by unfold BooleanDispatch.limit NextScheduler.bound; omega,lt,?_⟩ ?_)⟩
      · intro t; rw [h] at t; contradiction
      · simp only [machine,tick,h,if_true,out]
        exact .refl _
    cases o with
    | «next» c => exact tr c none ar
    | always c => exact tr c (some true) ar
    | «until» c => exact tr c (some false) ar
    | atom _ | neg | disj => exact localRun _ eq trivial
  obtain ⟨n,k,t⟩ := go _ rfl
  refine ⟨n+1,by omega,.step rfl ⟨Nat.le_of_lt lt,by unfold NextScheduler.bound; omega,
    fun _ => ok⟩ ?_⟩
  simp only [machine,tick,RegionProgram.machine,dif_pos lt]
  exact t

theorem path {s y : RegionProgram.State} {d : Nat} (p : Path R (L) s d y)
    (bits : RegionHistory.Bits Q s) :
    ∃ n ≤ (298*M+62)*d, Path A (B) (.fetch s) n (.fetch y) := by
  induction p with
  | refl => exact ⟨0,Nat.zero_le _,.refl _⟩
  | @step z y n live ok _ ih =>
    obtain ⟨k,h,t⟩ := single x u os z bits ok
    have e : Path R (L) z 1 ((R).tick z) := .step live ok (.refl _)
    obtain ⟨r,l,p⟩ := ih (RegionHistory.preserved _ _ _ _ e bits)
    exact ⟨k+r,by rw [Nat.mul_succ]; omega,join t p⟩

end ATL.Complexity.StrategicExpansion
