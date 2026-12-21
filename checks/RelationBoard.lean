import ATL.Encoding.RelationPrice

namespace ATL.Checks.RelationBoard
open Encoding Encoding.Listed Relation

def one : Block.Positive := ⟨1,by decide⟩
def two : Block.Positive := ⟨2,by decide⟩
def first (i : Fin 2) := i.val == 0

def grid (last : List (Fin 4)) : Board two one 4 where
  start := 3
  rows i := {
    labels := #v[i.val == 0]
    moves := fun a => if a.val = 0 then [[0,1],[2,3]] else [[0,2],last]
    positive := by intro; split <;> simp }

def trial (x : List (Fin 4)) (ok : Bool) :=
  let g := grid [1,3]
  let h := grid x
  let want := if ok then some true else none
  [false,true].all fun b =>
    solve g h first b == want && solve h g first b == want

/-- info: true -/
#guard_msgs in
#eval [[1,3],[3,1],[1,1,3]].all (fun x => trial x true) &&
  [[],[1],[2,3],[0,1],[0,1,2,3]].all (fun x => trial x false)

def chain (n : Nat) (lit : Bool) : Board one one (n+1) where
  start := ⟨n,Nat.lt_succ_self _⟩
  rows i := {
    labels := #v[lit && i.val == 0]
    moves := fun _ => [[⟨i.val-1,by omega⟩]]
    positive := by intro; simp }

/-- A mismatch travels one edge per round. -/
def delay (n : Nat) (b : Bool) :=
  let x := chain (n+1) true
  let y := chain 0 false
  let c := fun _ : Fin one.val => b
  let run := RelationCheck.compute (table x c) (table y c) b
  RelationCheck.get (run n) x.start y.start &&
    !(RelationCheck.get (run (n+1)) x.start y.start) && solve x y c b == some false

/-- info: true -/
#guard_msgs in
#eval (List.range 10).all fun n => delay n false && delay n true

/-- Both systems have one player and ordinary simulation in both
directions. The extra state at the left root is strictly simulated. -/
def branch (extra : Bool) : Board one one 5 where
  start := 0
  rows i := {
    labels := #v[i.val == 4]
    moves := fun _ => match i.val with
      | 0 => if extra then [[1],[2]] else [[2]]
      | 1 => [[3]]
      | 2 => [[3],[4]]
      | _ => [[i]]
    positive := by intro; cases extra <;> split <;> simp }

def compare (x y : Board one one 5) (b : Bool) := solve x y (fun _ => true) b

/-- info: (some true, some true, some false) -/
#guard_msgs in
#eval (compare (branch true) (branch false) false,compare (branch false) (branch true) false,
  compare (branch true) (branch false) true)

end ATL.Checks.RelationBoard
