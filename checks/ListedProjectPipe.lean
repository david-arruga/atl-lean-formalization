import ATL.Encoding.ListedProjectBound

namespace ATL.Checks.ListedProjectPipe
open Encoding Encoding.Listed Encoding.Listed.Wire Encoding.Listed.Wire.Pull
open Project Forward

def exercise (r : Row k p q) (w : Word) : Bool :=
  let v := [true,false,true]
  let src := (List.finRange k).flatMap (fun a => (Field.dest q).list.list.bits (r.moves a)) ++ w
  let out := (fullProfiles r.menus).flatMap fun j =>
    (List.finRange k).flatMap fun i => (Field.dest q).list.bits ((r.moves i).get (j i))
  let t := Pipe.time r
  let s := Forward.Local.run Pipe.prog (t-1) (Pipe.boot k q src v)
  let z := Forward.Local.step Pipe.prog s
  !Pipe.prog.final s.pc && Pipe.prog.final z.pc &&
    z.data == (Batch.extend (Project.store q src [] [] [] (out.reverse ++ v) 0) [] [] []) &&
    2*t ≤ Pipe.budget k (Batch.menus r).length (entries r.menus)

def grid (x : List (Fin 4)) : Row 2 1 4 where
  labels := #v[true]
  moves a := if a = 0 then [[0,1],[2,3]] else [[0,2],x]
  positive _ := by split <;> simp

def wide (n : Nat) : Row 1 1 5 where
  labels := #v[false]
  moves _ := [4] :: (List.range n).map fun i => [⟨i%5,by omega⟩]
  positive _ := by simp

def thin (k : Nat) : Row k 1 1 where
  labels := #v[false]
  moves _ := [[0]]
  positive _ := by decide

/-- info: true -/
#guard_msgs in
#eval [[1,3],[],[1,3,1],[2,3],[0,2]].all fun x =>
  [[],[true],[false,false,true]].all (exercise (grid x))

/-- info: true -/
#guard_msgs in
#eval [0,1,2,3,4,7,8,15,16,31,32].all fun n =>
  exercise (wide n) [true,false] && exercise (thin (min n 12)) [false,true]

def physical (r : Row k p q) :=
  let t := Pipe.time r
  let a := Forward.Local.install (Pipe.boot k q (Batch.menus r ++ [true]) [])
  let m := Forward.Local.after Pipe.prog (2*t-1) a
  let z := Forward.Local.pulse Pipe.prog m
  let bits := (Batch.table r).reverse
  !Forward.Local.stopped Pipe.prog m.phase && Forward.Local.stopped Pipe.prog z.phase &&
    z.tapes.out.head == bits.length && z.tapes.out.cells 0 == none &&
    (List.range bits.length).all (fun i => z.tapes.out.cells (z.tapes.out.head-i) == bits[i]?)

/-- info: true -/
#guard_msgs in
#eval physical (thin 0) && physical (thin 2) && physical (grid [1,3]) && physical (wide 4)

end ATL.Checks.ListedProjectPipe
