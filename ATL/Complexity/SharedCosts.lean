import ATL.Complexity.SharedSchedule

/-! Composition of the charges covered so far. Distinguish menu tests,
scheduling and result slots from graph program blocks. The latter start
with the two numeric endpoint banks already available. -/
namespace ATL.Complexity.SharedCosts
open Encoding
variable {k q p : Nat}
open SharedTable
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "K" => x.players.val

open SharedSchedule Instructions

def graph (d : Table q p) (a : Vector Bool k) (guard : Fin q → Bool) :=
  TableBudget.cost (SharedArena.emit d (SparseEval.read a) guard)

def charge (d : Table q p) : Op k p → Stack q → Nat
  | .next m, _ | .always m, _ => graph d m (fun _ => true)
  | .until m, v :: _ => graph d m (SparseEval.read v)
  | _, _ => 0

def blocks (d : Table q p) : List (Op k p) → Stack q → Nat
  | [], _ => 0
  | o :: os, st =>
    let localCost := charge d o st
    match step d o st with
    | none => localCost
    | some t => localCost + blocks d os t

local notation "M" => x.game.transitionCount
local notation "D" => DirectoryScan.compile (dense x)
theorem instruction (o : Op K x.atoms.val) (st : Stack Q) :
    charge D o st ≤ 66*M+6 := by
  rw [DirectoryScan.eq]
  have h (m : Vector Bool K) (P : Fin Q → Bool) :
      graph (spec x) m P ≤ 66*M+6 := (TableBudget.bounds x (SparseEval.read m) P).2.2
  unfold charge
  split <;> first | apply h | omega

theorem program (os : List (Op K x.atoms.val)) (st : Stack Q) :
    blocks D os st ≤ (66*M+6)*os.length := by
  induction os generalizing st with
  | nil => simp [blocks]
  | cons o os ih =>
    have h := instruction x o st
    rw [blocks,List.length_cons,Nat.mul_succ]
    split
    · omega
    · rename_i v _
      have := ih v
      omega

theorem accounted (f : InputFormula K x.atoms.val) :
    DirectoryScan.decisions (dense x) + (emit f []).length*(Q+1) +
        blocks D (emit f []) [] ≤ Q*K + 74*M*f.decode.nodeCount := by
  have a := program x (emit f []) []
  rw [SharedSchedule.length] at a
  rw [DirectoryScan.tests,SharedSchedule.length,Nat.mul_comm _ (Q+1)]
  have l := DenseArena.states x.game
  have p := x.states.property
  have b := Nat.mul_le_mul_right f.decode.nodeCount
    (show Q+1+(66*M+6) ≤ 74*M by omega)
  rw [Nat.add_mul] at b
  omega

theorem coversNext (z : SparseArena.Output) (h : SharedGraph.Fits q z) :
    GraphBudget.next (SparseGraph.bounded z.limit (z.first ++ z.second) h.endpoints)
      h.capacity ≤ TableBudget.cost z := by
  apply Nat.le_trans (GraphBudget.nextBound _ h.capacity)
  have := h.capacity
  simp only [TableBudget.cost,TableBudget.count,SparseGraph.bounded,List.length_pmap]
  omega

end ATL.Complexity.SharedCosts
