import ATL.Complexity.SharedTable

/-! Read a successor at its row position, or redirect it to its source.
The array stays shared even if all outgoing moves are redirected. -/
namespace ATL.Complexity.GuardedRead
open Encoding
variable {k q p : Nat}
open SharedTable
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "K" => x.players.val

def edges (keep : Bool) (s : Fin q) (b : Nat) (ranks : List Nat) (ys : Array (Fin q)) :=
  ranks.mapIdx fun i n => (b+n,if keep then (ys[i]?.getD s).val else s.val)

theorem zip (keep : Bool) (s : Fin q) (b : Nat) (xs : List Nat) (ys : List (Fin q))
    (h : xs.length = ys.length) :
    edges keep s b xs ys.toArray =
      List.zipWith (fun i t => (b+i,t)) xs
        (ys.map fun t => (if keep then t else s).val) := by
  unfold edges
  apply List.ext_getElem
  · simp [h]
  · intro i l _
    have hi : i < ys.toArray.size := by simpa [h] using l
    rw [List.getElem_mapIdx,List.getElem_zipWith,List.getElem_map,
      Array.getElem?_eq_getElem hi,List.getElem_toArray]
    cases keep <;> rfl

variable (a : Fin x.players.val → Bool) (P : Fin x.states.val → Bool) (s : Fin x.states.val)

theorem aligned :
    (ProposalStream.run a (spec x).active[s.val]).rows.length = (spec x).targets[s.val].size := by
  rw [active,SharedTable.length,ProposalStream.length]

theorem stopped (b : Nat) :
    edges (P s) s b (ProposalStream.run a (spec x).active[s.val]).rows
      (spec x).targets[s.val] =
    List.zipWith (fun n t => (b+n,t)) (ProposalStream.run a (spec x).active[s.val]).rows
      (SparseArena.prepare (x.game.stopOutside P) s).targets := by
  have h := aligned x a s
  rw [targets,List.size_toArray] at h
  rw [targets,zip _ _ _ _ _ h,List.map_map]
  rfl

end ATL.Complexity.GuardedRead
