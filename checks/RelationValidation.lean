import checks.RelationPhysical
import ATL.Encoding.RelationConsumerSpec

namespace ATL.Checks.RelationValidation
open Encoding Encoding.Listed Relation Validation
open RelationReader (one three sample)
open RelationPhysical (matchesTape)
open Wire.Pull.Project

def drive {K : Nat} : Nat → State K → Option (State K)
  | 0,_ => none
  | t+1,s => if stopped s then some s else drive t (tick s)

def trial (K : Nat) (w : Word) (pass : Bool) : Bool :=
  let check := (limited K w false).1.isSome == pass && (limited K w true).1.isSome == pass
  check && match drive (min 200000 (Validation.price K w.length)+1) (Validation.start K w),
      permitted K w with
    | some .reject,none => !pass
    | some (.pass l r m),some z =>
      pass && [false,true].all (fun b => Consumer.observe (K := K) (.pass l r m) b == (limited K w b).1) &&
        matchesTape (Model.result (source (lhs z))).reverse l &&
        matchesTape (Model.result (source (rhs z))).reverse r &&
        matchesTape z.mask.toList.reverse m
    | _,_ => false

def examplePair (x y : List (Fin 3)) : Instance :=
  let row : List (Fin 3) → Fin 3 → Row 1 1 3 := fun last i =>
    ⟨#v[i == 0],fun _ => [if i == 2 then last else [i]],by simp⟩
  ⟨⟨one,one,three,⟨0,by decide⟩,row x⟩,#v[false],three,⟨1,by decide⟩,row y⟩

/-- info: true -/
#guard_msgs in
#eval [[2],[1,1],[],[0,2]].all fun x => [[2],[1,1],[],[0,2]].all fun y =>
  trial 1 (pair.bits (examplePair x y)) (x.eraseDups.length == 1 && y.eraseDups.length == 1)

/-- info: (true, some false, some false) -/
#guard_msgs in
#eval let w := pair.bits (examplePair [2] [2])
      (trial 1 w true,(limited 1 w false).1,(limited 1 w true).1)

/-- info: true -/
#guard_msgs in
#eval let w := pair.bits (sample one three one false)
      trial 1 w true && trial 0 w false && trial 2 w true && trial 1 (w++[false]) false &&
      trial 1 (pair.bits (sample one one one true)) false &&
      trial 3 (pair.bits (sample three one one false)) true &&
      (List.range w.length).all (fun i => trial 1 (w.take i) false)

end ATL.Checks.RelationValidation
