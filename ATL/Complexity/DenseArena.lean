import ATL.Complexity.ProposalMove
import ATL.Model.NumberedArena

/-! States precede disjoint blocks of proposals. All numbers are used.
The size bound counts joint moves, including duplicate successors. -/
namespace ATL.Complexity.DenseArena
open Encoding Game.MoveArena
variable {k q p : Nat} (S : FiniteCGS k q p) (a : Fin k → Bool)
local notation "C" => (fun i => a i = true)
local notation "G" => S.toModel.toGame

open ProposalMove ProposalBlocks
abbrev Vertex := Node G C
abbrev Id := Fin (q + total (width S a))

def number : Vertex S a → Id S a
  | .original s => Fin.castAdd _ s
  | .pending s m => Fin.natAdd q (pack (width S a) s (ProposalMove.number S a s m))

def vertex (i : Id S a) : Vertex S a :=
  Fin.addCases (motive := fun _ => Vertex S a) Node.original
    (fun j =>
      let y := locate (width S a) j
      Node.pending y.1 (move S a y.1 y.2)) i

theorem decode (v : Vertex S a) : vertex S a (number S a v) = v := by
  cases v with
  | original s => rw [number,vertex,Fin.addCases_left]
  | pending s m =>
    rw [number,vertex,Fin.addCases_right,get]
    exact congrArg (Node.pending s) (ProposalMove.decode S a s m)

theorem encode (i : Id S a) : number S a (vertex S a i) = i := by
  cases i using Fin.addCases with
  | left s => rw [vertex,Fin.addCases_left]; rfl
  | right j =>
    rw [vertex,Fin.addCases_right]
    simp only [number,ProposalMove.encode,put]

theorem pending (s : Fin q) (j : Joint (menus S s)) :
    (number S a (.pending s (fun i _ => j i))).val =
      q + (offset (width S a) s + (ProposalRank.rank (menus S s) a j).val) := by
  change q + (offset (width S a) s + (ProposalMove.number S a s (fun i _ => j i)).val) = _
  rw [ProposalMove.row S a s j]

theorem states : q ≤ S.transitionCount := by
  have e := GameBounds.sum_mono (List.finRange q) (fun _ => 1)
    (fun s => FiniteCGS.actionProduct (S.moveCount s)) (by
      intro s
      have h := GameBounds.product_eq (menus S s)
      exact Nat.le_trans (entries_pos _) (Nat.le_of_eq h.symm))
  have f (l : List (Fin q)) : (l.map (fun _ => 1)).sum = l.length := by
    induction l <;> simp_all only [List.map_nil,List.sum_nil,List.length_nil,List.map_cons,List.sum_cons,List.length_cons,Nat.add_comm]
  rw [f,List.length_finRange] at e
  exact e

theorem proposals : total (width S a) ≤ S.transitionCount := by
  rw [sum]
  apply GameBounds.sum_mono
  intro s
  exact Nat.le_trans (ProposalRank.bounded (menus S s) a)
    (Nat.le_of_eq (GameBounds.product_eq (menus S s)).symm)

theorem size : q + total (width S a) ≤ 2*S.transitionCount := by
  rw [Nat.two_mul]
  exact Nat.add_le_add (states S) (proposals S a)

end ATL.Complexity.DenseArena
