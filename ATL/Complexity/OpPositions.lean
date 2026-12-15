import ATL.Complexity.BitTrack
import ATL.Encoding.Instructions
import ATL.Encoding.TreeScan

/-! Starts of variable-length instructions. Reading from these
addresses recovers the operator and its entire remaining suffix. -/
namespace ATL.Complexity.OpPositions
open Encoding Instructions TreeScan BitTrack

variable {k p : Nat}
def arity : Op k p → Nat
  | .atom _ => 0
  | .disj | .until _ => 2
  | _ => 1

def bits (ops : List (Op k p)) := ops.foldr put []

theorem token_put (o : Op k p) (r : Word) :
    token k p (put o r) = some (arity o,r) := by
  cases o <;> simp [put,token,arity,readIndex_putIndex,RowScan.mask]

theorem append (o : Op k p) (r : Word) : put o r = put o [] ++ r := by
  cases o <;> simp [put,← putIndex_append]

theorem width (o : Op k p) : 3 ≤ (put o []).length := by
  simpa using (progress (token_put o [])).1

def starts (i : Nat) : List (Op k p) → List Nat
  | [] => []
  | o :: os => i :: starts (i+(put o []).length) os

def marks (m : Marks) : List Nat → Marks
  | [] => m
  | i :: is => marks (set m i) is

theorem marked (m : Marks) (is : List Nat) (j : Int) :
    marks m is j = true ↔ m j = true ∨ ∃ i ∈ is, j = i := by
  induction is generalizing m with
  | nil => simp [marks]
  | cons i is ih =>
    rw [marks,ih]
    simp [BitTrack.set]
    grind

theorem ordered (i : Nat) (ops : List (Op k p)) :
    (starts i ops).Pairwise (· < ·) ∧
      ∀ j ∈ starts i ops, i ≤ j ∧ j < i+(bits ops).length := by
  induction ops generalizing i with
  | nil => simp [starts]
  | cons o os ih =>
    obtain ⟨ord,range⟩ := ih (i+(put o []).length)
    have := width o
    rw [starts,List.pairwise_cons,bits,List.foldr_cons,append o (os.foldr put []),List.length_append (as := put o [])]
    refine ⟨⟨fun j h => by have := range j h; omega,ord⟩,?_⟩
    intro j h
    rcases List.mem_cons.mp h with rfl | t
    · omega
    · have b := range j t
      unfold bits at b
      omega

theorem decode (u : Word) (ops : List (Op k p)) :
    (starts u.length ops).map (fun i =>
      (Instructions.read k p ((u ++ bits ops).drop i)).map Prod.fst) = ops.map some := by
  induction ops generalizing u with
  | nil => simp [starts]
  | cons o os ih =>
    rw [starts,List.map_cons,List.map_cons,show bits (o :: os) = put o (bits os) from rfl,
      List.drop_left,read_put,append,← List.append_assoc,← List.length_append,ih]
    rfl

end ATL.Complexity.OpPositions
