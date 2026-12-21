import ATL.Encoding.ListedProjectPhysical

namespace ATL.Checks.ListedProjectResolve
open Encoding Encoding.Listed Encoding.Listed.Wire.Pull
open Project Forward

def row (x y : List (Fin 3)) : Row 2 1 3 where
  labels := #v[false]
  moves a := [if a = 0 then x else y]
  positive _ := by simp

def exercise (x y : List (Fin 3)) :=
  let r := row x y
  let common := (List.finRange 3).filter fun t => x.contains t && y.contains t
  let z := [true,false]
  let src := (Field.dest 3).list.bits x ++ (Field.dest 3).list.bits y
  let t := Resolve.time r
  let m := Resolve.drive (t-1) (Resolve.boot 2 3 src z true)
  let a := Forward.Local.step Resolve.prog m
  let o := (common.reverse.flatMap fun i => putIndex i []).reverse ++ z
  !Resolve.prog.final m.pc && Resolve.prog.final a.pc && a.pc.2.valid == (common.length == 1) &&
    a.data == Resolve.data [] [] [true,true] o 2 0 0

def small : List (List (Fin 3)) := [] :: (List.finRange 3).flatMap fun i =>
  [i] :: (List.finRange 3).map fun j => [i,j]

/-- info: true -/
#guard_msgs in
#eval small.all fun x => small.all (exercise x)

def mixed (last : List (Fin 4)) : Row 2 1 4 where
  labels := #v[true]
  moves i := if i = 0 then [[0,1],[2,3]] else [[0,2],last]
  positive _ := by split <;> simp

def trial (r : Row k p q) :=
  let t := Resolve.time r
  let s := Resolve.boot k q (Batch.table r) [] true
  let z := Resolve.drive t s
  z.pc.2.valid == r.run.ok && Resolve.prog.final z.pc &&
    (!r.run.ok || z.data.out == (r.emit (fullProfiles r.menus)).bits.reverse)

/-- info: true -/
#guard_msgs in
#eval [[1,3],[1,1,3],[],[2,3],[0,2],[0,1,2,3]].all fun x => trial (mixed x)

end ATL.Checks.ListedProjectResolve
