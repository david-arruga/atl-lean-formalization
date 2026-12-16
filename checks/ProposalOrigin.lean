import ATL.Complexity.SparseNext

/-! A diagnostic for an erroneous implementation that keys proposals
by the local number alone. Two states each have one move and a self-loop.
Quotienting the two proposal nodes creates a spurious response. -/
namespace ProposalOrigin
open ATL ATL.Complexity

def game : FiniteCGS 1 2 1 where
  players_pos := by decide
  label s _ := s = 0
  moveCount _ _ := 1
  moves_pos _ _ := by decide
  transition s _ := s

def mask (_ : Fin 1) := true
def goal (s : Fin 2) := s == 0

def collapse (i : Fin 4) : Fin 3 := if h : i.val < 2 then ⟨i.val,by omega⟩ else 2

def merged : WorklistMap.Edges 3 :=
  (DenseEdges.edges game mask).map fun e => (collapse e.1,collapse e.2)

theorem separate : DenseEdges.edges game mask = [(0,2),(1,3),(2,0),(3,1)] := by
  decide

theorem spurious :
    game.toModel.cpre (fun i => mask i = true) (fun s => goal s = true) 0 ∧
    (SparseNext.applyGraph goal merged (by decide))[0] = false := by
  constructor
  · exact ⟨fun _ _ => (0 : Fin 1),fun _ _ => rfl⟩
  · rw [merged,separate]
    decide

#print axioms separate
#print axioms spurious

end ProposalOrigin
