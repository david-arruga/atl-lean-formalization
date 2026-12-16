import ATL.Complexity.SparseSolve

/-! Transfer the counter solution through the verified change of
numbering. The two worklists may see different queue orders. -/
namespace ATL.Complexity.SparseTemporal
open Encoding Game.MoveArena
variable {k q p : Nat} (S : FiniteCGS k q p) (a : Fin k → Bool)
local notation "C" => (fun i => a i = true)
local notation "G" => S.toModel.toGame

open Attractor.Indexed DenseArena DenseEdges SparseSolve
variable (T : Fin q → Bool) (s : Fin q)

theorem transfer (player : Bool) :
    (compute S a player T)[s.val] =
      (solve (S.numberedEdges C) (fun i => owner q player (rename S a i))
        (fun i => target T (rename S a i))).counters.seen (S.arenaId C (.original s)) := by
  rw [atState,WorklistMap.iso _ _ _ (edges S a) (owner q player) (target T)
    (rename S a) (back S a) (forward S a) (reverse S a)
    (fun _ => rfl) (fun _ => rfl) (relabel S a)]
  rw [rename,FiniteCGS.node_id]
  rfl

theorem reachEq : (compute S a false T)[s.val] = S.numberedReach C T s := by
  rw [transfer]
  unfold FiniteCGS.numberedReach
  have ne (n : Nat) : ¬ q+n < q := by omega
  congr 3
  all_goals funext i; unfold rename; cases S.arenaNode C i <;> simp [number,owner,target,ne] <;> rfl

def safety := (compute S a true (fun i => !T i)).map (!·)

theorem safetyEq : (safety S a T)[s.val] = S.numberedSafe C T s := by
  rw [safety,Vector.getElem_map,transfer]
  unfold FiniteCGS.numberedSafe
  have ne (n : Nat) : ¬ q+n < q := by omega
  congr 4
  all_goals funext i; unfold rename; cases S.arenaNode C i <;> simp [number,owner,target,ne] <;> try rfl
  exact (Bool.not_not _).symm

theorem always : (safety S a T)[s.val] = true ↔ S.toModel.safe C (fun i => T i = true) s := by
  rw [safetyEq,FiniteCGS.numberedSafe_correct]

def untilRegion (P : Fin q → Bool) := compute (S.stopOutside P) a false T

theorem untilCorrect (P : Fin q → Bool) :
    (untilRegion S a T P)[s.val] = true ↔
      S.toModel.reachUntil C (fun i => P i = true) (fun i => T i = true) s := by
  rw [untilRegion,reachEq,FiniteCGS.numberedReach_correct,FiniteCGS.stoppedReach_iff]

end ATL.Complexity.SparseTemporal
