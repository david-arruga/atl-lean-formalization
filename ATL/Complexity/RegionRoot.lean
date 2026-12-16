import ATL.Complexity.RegionProgram

/-! All-state output from the indexed instruction schedule and a
single setup. Initial stack and region banks may contain stale data. -/
namespace ATL.Complexity.RegionRoot
open Encoding EndpointDirectory RegionBank RegionStack WordPath SharedTable RegionProgram
open Instructions (Op)
variable {q k p : Nat} (u : IndexKernel.Input) (ids bits : IndexMemory.Bank)

def init : State := ⟨0,⟨0,ids,bits⟩⟩

def exec (d : Dense k q p) (os : Array (Op k p)) : Option (Vector Bool q) :=
  (DenseSetup.setup d).map fun z =>
    let w := execute (machine z.2 z.1 u os) os.size (init ids bits)
    Vector.ofFn (peek w.mem)

def code (f : InputFormula k p) := (SharedSchedule.emit f []).toArray

variable (x : GameInput) (f : InputFormula x.players.val x.atoms.val)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "D" => pack (spec x)
local notation "L" => f.decode.nodeCount

theorem length (g : InputFormula k p) : (code g).size = g.decode.nodeCount := by
  rw [code,List.size_toArray,SharedSchedule.length]

theorem path :
    ∃ w, Path (machine D M u (code f)) ((L)*Q+(L)) (init ids bits) (L) ⟨L,w⟩ ∧
      Holds w (L) [SparseEval.eval x f] := by
  have e := EndpointSchedule.agreement u x f
  rw [EndpointSchedule.execute,DirectoryScan.eq] at e
  have h := RegionProgram.path D M u (code f) _ 0 ⟨0,ids,bits⟩ [] _
    rfl (Nat.le_refl _) e (by intro j hj; simp [code,hj]) (by simp [code])
  rwa [length,SharedSchedule.length] at h

theorem agree : exec u ids bits (dense x) (code f) = some (RegionEval.eval x f).bits := by
  obtain ⟨w,p,h⟩ := path u ids bits x f
  have z := stops p (by simp [machine,length]) (Nat.le_of_eq (length f).symm)
  rw [exec,DenseSetup.correct,Option.map_some]
  dsimp only
  rw [z]
  rw [Holds] at h
  simp only [h.2.2.1,RegionInstruction.one,SparseEval.agree]

theorem semantic (s : Fin x.states.val) :
    (exec u ids bits (dense x) (code f)).map (fun v => v[s.val]) = some true ↔
      x.game.toModel.Satisfies f.decode s := by
  rw [agree,Option.map_some,Option.some.injEq]
  exact RegionEval.semantic x f s

end ATL.Complexity.RegionRoot
