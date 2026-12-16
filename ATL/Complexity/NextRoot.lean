import ATL.Complexity.NextExpansion

/-! Indexed code with arbitrary temporal nesting. Only the X branch
has been expanded. The path length below counts mixed transitions. -/
namespace ATL.Complexity.NextRoot
open Encoding EndpointDirectory SharedTable WordPath
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "D" => pack (spec x)
variable (u : IndexKernel.Input)
open NextScheduler
open Instructions (Op)
variable (ids bits : IndexMemory.Bank)
variable {k q p : Nat}

def fuel (m N : Nat) := (148*m+22)*N+1

def exec (d : Dense k q p) (os : Array (Op k p)) : Option (Vector Bool q) :=
  (DenseSetup.setup d).bind fun z =>
    match execute (machine z.2 z.1 u os) (fuel z.1 os.size)
        (.fetch (RegionRoot.init ids bits)) with
    | .done s => some (Vector.ofFn (RegionStack.peek s.mem))
    | _ => none

variable (f : InputFormula x.players.val x.atoms.val)
local notation "O" => RegionRoot.code f
local notation "A" => machine D M u (RegionRoot.code f)
local notation "N" => f.decode.nodeCount
local notation "B" => bound K Q M f.decode.nodeCount

theorem path :
    ∃ n ≤ fuel M N, ∃ w,
      Path A (B) (.fetch (RegionRoot.init ids bits)) n (.done ⟨N,w⟩) ∧
      RegionStack.Holds w (N) [SparseEval.eval x f] ∧ RegionHistory.Bits Q ⟨N,w⟩ := by
  obtain ⟨w,p,h⟩ := RegionRoot.path u ids bits x f
  have len := RegionRoot.length f
  have r : Path (RegionProgram.machine D M u O) ((O).size*Q+(O).size)
      (RegionRoot.init ids bits) (N) ⟨N,w⟩ := by rw [len]; exact p
  obtain ⟨n,k,t⟩ := NextExpansion.path x u O r (RegionHistory.initial _ _)
  rw [len] at t
  refine ⟨n+1,by unfold fuel; omega,w,join t ?_,h,RegionHistory.preserved _ _ _ _ p (RegionHistory.initial _ _)⟩
  have no : ¬ (N) < (O).size := by rw [len]; omega
  refine .step rfl ⟨Nat.le_of_eq len.symm,?_,fun l => False.elim (no l)⟩ ?_
  · unfold bound
    rw [len]
    omega
  · simp only [machine,tick,dif_neg no]
    exact .refl _

theorem agree : exec u ids bits (dense x) O = some (RegionEval.eval x f).bits := by
  obtain ⟨n,k,w,p,h,_⟩ := path x u ids bits f
  have l : n ≤ fuel M (O).size := by rw [RegionRoot.length]; exact k
  rw [exec,DenseSetup.correct,Option.bind_some]
  dsimp only
  rw [stops p rfl l]
  rw [RegionStack.Holds] at h
  simp only [h.2.2.1,RegionInstruction.one,SparseEval.agree]

theorem semantic (s : Fin Q) :
    (exec u ids bits (dense x) O).map (fun v => v[s.val]) = some true ↔
      x.game.toModel.Satisfies f.decode s := by
  rw [agree,Option.map_some,Option.some.injEq]
  exact RegionEval.semantic x f s

end ATL.Complexity.NextRoot
