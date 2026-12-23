import ATL.Encoding.RelationStackTime

namespace ATL.Checks.RelationStackTime
open Complexity Encoding Listed.Relation.StackSweep
open Listed.Forward.Stack

/-- Move the first bit into the empty lane, pop the input, then compare
the saved bit with the new top. Reject words with fewer than two bits. -/
def sample : Controller (Fin 4) Bool where
  start := 0
  answer q := if q == 2 then some false else if q == 3 then some true else none
  input b i := if i then none else some b
  rule q v :=
    if q == 0 then
      (1, fun i => if i then (none,match v false with
        | none => .keep
        | some b => .push b) else (some false,.pop))
    else
      (if (v true).isSome && v false == v true then 3 else 2,fun i => (some i,.keep))

def trial (w : Word) : Bool :=
  let M := machine sample (Numbering.fin 4) bitCode
  let t := DoubleSweep.cost w.length 2
  let ans := match w with | a::b::_ => a == b | _ => false
  (List.range t).all (fun j => (M.observe w j).isNone) &&
    M.observe w t == some ans && (M.run w t).head == 0

#guard [[],[true],[false],[true,false],[false,true],[false,false],[true,true],
  [true,false,true],[true,true,false]].all trial

def hole : Controller (Fin 4) Bool :=
  { sample with input := fun b _ => if b then some b else none }

example : ¬ Aligned hole := by
  intro h
  have eq := (aligned_iff hole).mp h [false,true]
  have e := congrArg (fun xs => xs.map (fun v => v false)) eq
  change [some true,none] = [none,some true] at e
  contradiction

end ATL.Checks.RelationStackTime
