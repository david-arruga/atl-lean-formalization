import ATL.Encoding.RelationStackSweep

namespace ATL.Checks.RelationStackSweep
open Complexity DoubleSweep Encoding Listed.Relation.StackSweep
open Listed.Forward.Stack

def cmd (x : Fin 4) : Op :=
  match x.val with
  | 0 => .keep
  | 1 => .pop
  | 2 => .push false
  | _ => .push true

def route (x : Fin 3) : Option Bool :=
  if x == 0 then none else some (x == 2)

def trial (x y : Word) (u v : Fin 12) : Bool :=
  let m := max x.length y.length
  let s := fun i : Bool => if i then y else x
  let a := fun i : Bool =>
    let k := if i then v.val else u.val
    (route ⟨k%3,by omega⟩,cmd ⟨k%4,by omega⟩)
  let d : Controller Bool Bool :=
    ⟨false,fun _ => none,fun _ => blank,fun _ top => (top true == top false,a)⟩
  let z := step (program d) (home false) (columns s 0 m)
  let expected := columns (apply a s) 0 (m+1)
  z.1.1 == (x.head? == y.head?) && z.1.2.isNone && z.2.length == m+1 &&
    [false,true].all fun i => z.2.map (fun c => c i) == expected.map (fun c => c i)

def inputs : List Word := [[],[true],[false],[true,false],[false,true,true]]

#guard inputs.all fun x => inputs.all fun y =>
  (List.finRange 12).all fun u => (List.finRange 12).all (trial x y u)

end ATL.Checks.RelationStackSweep
