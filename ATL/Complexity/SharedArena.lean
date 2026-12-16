import ATL.Complexity.GuardedRead

/-! A single shared table suffices at every mask and guard. Equality
of the full output includes both edge lists and all recorded counts. -/
namespace ATL.Complexity.SharedArena
open Encoding
variable {k q p : Nat}
open SharedTable
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "K" => x.players.val

open SparseArena

def buildRows (d : Table q p) (a : Fin k → Bool) (P : Fin q → Bool) :
    List (Fin q) → Nat → Output
  | [], b => ⟨[],[],b,0,0⟩
  | s :: ss, b =>
    let active := d.active[s.val]
    let w := ProposalStream.width (ProposalStream.mask a) active
    let tail := buildRows d a P ss (b+w)
    let z := ProposalStream.run a active
    ⟨z.rows.map (fun i => (s.val,b+i)) ++ tail.first,
      GuardedRead.edges (P s) s b z.rows d.targets[s.val] ++ tail.second,
      tail.limit,z.visits+tail.visits,active.length+tail.digits⟩

def emit (d : Table q p) (a : Fin k → Bool) (P : Fin q → Bool) :=
  buildRows d a P (List.finRange q) q

variable (a : Fin x.players.val → Bool) (P : Fin x.states.val → Bool)
theorem rows (ss : List (Fin Q)) (b : Nat) :
    buildRows (spec x) a P ss b =
      build a (ss.map (SparseArena.prepare (x.game.stopOutside P))) b := by
  induction ss generalizing b with
  | nil => rfl
  | cons s ss ih =>
    rw [buildRows,List.map_cons,build]
    simp only [ih,GuardedRead.stopped]
    rw [SharedTable.active]
    rfl

theorem stopped : emit (spec x) a P = run a (x.game.stopOutside P) :=
  rows x a P _ _

theorem plain : emit (spec x) a (fun _ => true) = run a x.game := by
  rw [stopped]
  rfl

end ATL.Complexity.SharedArena
