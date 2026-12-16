import ATL.Complexity.PrefixCompile

/-! The right child is evaluated first. Immediately before strong
until, the guard sits above the goal, even for nested operands. -/
namespace ATL.Complexity.PrefixUntil
open Encoding SharedSchedule EndpointDirectory SharedTable WordPath RegionStack
variable {k p : Nat}

def children (f g : InputFormula k p) := emit g (emit f [])

theorem order (c : Vector Bool k) (f g : InputFormula k p) :
    (RegionRoot.code (.until c f g)).toList = children f g ++ [.until c] := by
  simp [PrefixImage.order,Instructions.code,children,SharedSchedule.order]

variable (x : GameInput)
local notation "K" => x.players.val
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "D" => pack (spec x)
variable (f g : InputFormula x.players.val x.atoms.val)
local notation "L" => children f g
local notation "N" => List.length (children f g)

theorem operands (u : IndexKernel.Input) (ids bits : IndexMemory.Bank) :
    ∃ w, Path (RegionProgram.machine D M u (L).toArray) (N*Q+N)
      (RegionRoot.init ids bits) (N) ⟨N,w⟩ ∧ w.top = 2 ∧
      peek w = SparseEval.read (SparseEval.eval x f) ∧
      peek (pop w) = SparseEval.read (SparseEval.eval x g) := by
  have e : EndpointSchedule.run D M u L [] =
      some [SparseEval.eval x f,SparseEval.eval x g] := by
    rw [EndpointSchedule.program,children,compiled,compiled,SharedSchedule.run]
    rw [SparseEval.agree,SparseEval.agree,← WordEval.agree,← WordEval.agree]
    rfl
  obtain ⟨w,h,b⟩ := RegionProgram.path D M u (L).toArray L 0
    (RegionRoot.init ids bits).mem [] _ rfl (Nat.le_refl _) e
    (by intro j hj; simp [hj]) (by simp)
  have size := height b
  rw [Holds,Holds] at b
  simp only [List.size_toArray] at h
  exact ⟨w,h,size,b.2.2.1,b.2.2.2.2.2.1⟩

end ATL.Complexity.PrefixUntil
