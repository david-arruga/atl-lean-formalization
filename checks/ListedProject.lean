import ATL.Encoding.ListedProjectCost

namespace ATL.Checks.ListedProject
open Encoding Encoding.Listed Encoding.Listed.Wire Encoding.Listed.Wire.Pull
open Project

def matchesTape (t : Forward.Physical.Tape) (w : Word) : Bool :=
  t.head == w.length && t.cells 0 == none && t.cells (t.head+1) == none &&
    (List.range w.length).all (fun i => t.cells (t.head-i) == w[i]?)

def trace (a : Config) (t : Nat) (ok : Bool) (s : Store) :=
  let rec check : Nat → System → Bool
    | 0,m =>
      let b := zip matchesTape m.2 s
      verdict m.1 == some ok &&
        b.src && b.archive && b.actions && b.digits && b.low &&
        b.slots && b.items && b.width && b.used && b.out
    | n+1,m => (verdict m.1).isNone && check n (pulse m)
  check t (install a)

def trial (xs : List (List (Fin 3))) (n pad : Nat) : Bool :=
  let u := (Header.build n).digits ++ List.replicate pad false
  let w := (Field.dest 3).list.list.bits xs ++ [true,false,true,false]
  let o := [true,true,false]
  let expected := xs[n]?
  let result := expected.map (fun x => ((Field.dest 3).list.bits x).reverse ++ o)
  let t := 2*duration xs u
  t ≤ 14*(menuBits xs).length+6*u.length &&
    trace (.field,store 3 w [] [] u o 0) t expected.isSome
      (store 3 w [] [] [] (result.getD o) 0)

def sample (n : Nat) : List (List (Fin 3)) :=
  (List.range n).map fun i => ([[],[0],[1,1,2],[2,0]] : List (List (Fin 3)))[i%4]!

/-- info: true -/
#guard_msgs in
#eval (List.range 12).all fun d =>
  (List.range 15).all fun n => [0,4].all (trial (sample d) n)

/-- info: true -/
#guard_msgs in
#eval [1,2,4,8,16,32,64,128].all fun n =>
  [n-1,n,n+1].all fun i => trial (sample (n+1)) i 0

def mixed : Row 3 1 3 where
  labels := #v[true]
  moves a := if a = 0 then [[],[1,2],[1,2]] else if a = 1 then [[2,2]] else [[0],[1],[],[2]]
  positive a := by split <;> try split
                   all_goals decide

def walk (j : mixed.Profile) (as : List (Fin 3)) :=
  let w := as.flatMap (fun a => (Field.dest 3).list.list.bits (mixed.moves a)) ++ [true,true]
  let o := [false,true]
  let v := as.flatMap fun a => (Field.dest 3).list.bits ((mixed.moves a).get (j a))
  let t := ticks mixed j as
  t ≤ 24*(directory mixed as).length+4 &&
    trace (.load,store 3 w [] (stream mixed j as) [] o 0) t true
      (store 3 w [] [] [] (v.reverse ++ o) 0)

/-- info: true -/
#guard_msgs in
#eval (fullProfiles mixed.menus).all fun j =>
  [[],[0,1,2],[2,1,0],[0,2,0,1]].all (walk j)

end ATL.Checks.ListedProject
