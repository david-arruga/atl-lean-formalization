import ATL.Complexity.SATDirectionClock

/-! The cell answer is the next mathematical layer at every height.
The input bank contains just the previous layer at fixed addresses. -/
namespace ATL.Complexity.SATDirectionLayer
open Encoding SATDirectionMark SATDirectionTape SATDirectionProfile SATWitnessPort
open SATSlotCoverage SATRegisterAddress SATLive SATBankTape
open DecisionLink DecisionSeq TypeElimination.Voting
open SATWitnessLayers

variable (x : FormulaInput) (e : Eventuality x.players x.atoms)
  (v p d : Word) (i : Fin (rows x v).length)
local notation "B" => List.length (encodeFormula x)
local notation "rs" => rows x v

def input (h : Nat) := tape empty (SATDirectionAll.base
  (row x v p d (buffers x e rs h).1))

theorem call (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (cur : SATLiveChecks.Current x v d p i) (o : Nat) (atO : SATSite.At x o (target x e).2)
    (h : Nat) :
    ∃ t ≤ 2^(20*B+55), Call SATDirectionCell.machine o (input x e v p d h) t
      (Eventuality.layer x.tree e rs (h+1) i) (-3) (input x e v p d h) := by
  obtain ⟨_,le,path⟩ := SATDirectionCell.call x e v p d _ i pos reach cur
    (sizes x e rs h).1 o atO
  have eq : (fun j : Fin (rows x v).length =>
      SATWitnessChildren.read (buffers x e rs h).1 j.val) =
      Eventuality.layer x.tree e rs h := funext (layer x e rs h)
  rw [grow,eq] at path
  exact ⟨_,Nat.le_trans le (SATDirectionClock.bound B),path⟩

theorem table :
    (rows x v).length * ((rows x v).length * SATDirectionCell.cost B) ≤ 2^(28*B+55) := by
  have h := SATWitnessClock.width x v
  rw [show 28*B+55 = 4*B+(4*B+(20*B+55)) by omega,Nat.pow_add,Nat.pow_add 2 (4*B)]
  exact Nat.mul_le_mul h (Nat.mul_le_mul h (SATDirectionClock.bound B))

end ATL.Complexity.SATDirectionLayer
