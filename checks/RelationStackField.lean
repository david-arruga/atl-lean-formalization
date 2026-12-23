import checks.RelationStackBoth
import ATL.Encoding.RelationStackBinary

namespace ATL.Checks.RelationStackField
open Encoding Listed Listed.Relation Listed.Relation.StackSweep
open Forward VM

def trial {q : Nat} (xs : List (Fin q)) (i : Extra) (j : Fin 3) : Bool :=
  let fields := five [true] [false] [true,true] [true,false] [false,true]
  let s := replaceField fields i (Numeral.binary xs)
  let w := fun k => if k = j then Stack.unary (indexWidth q) else [true,false,true]
  let t := joinData (fun k : Port => [k.val % 2 == 0]) fields
  let e := replaceField fields i (xs.flatMap fun x => putHeader x.val [])
  RelationStackBoth.execute (fieldStage i j ()) (fieldBank s w t) (fieldBank e w t)
    (Numeral.time xs+3)

def allSlots {q : Nat} (xs : List (Fin q)) :=
  (List.finRange 5).all fun i => (List.finRange 3).all fun j => trial xs i j

#guard allSlots ([] : List (Fin 0))
#guard allSlots ([0,0] : List (Fin 1))
#guard allSlots ([2,1,2,0] : List (Fin 3))
#guard allSlots ([8,7,0,1] : List (Fin 9))

def four {q r : Nat} (u x : List (Fin q)) (v y : List (Fin r)) :=
  let w := fieldWidths q r
  let m := [false,true,true]
  let t := keepMenus (Stack.uniform [false,true]) [true] [false] [true,true]
  let s := fieldBank (binFields u x v y m) w t
  let e := fieldBank (unaryFields u x v y m) w t
  RelationStackBoth.execute (fourStage ()) s e (fourSteps u x v y)

def compare (member back : Bool) :=
  let z := RelationStackMenus.fork member
  let t := binarySteps z + (groupingSteps z+indexSteps z back)
  RelationStackBoth.answerAt (binarySuffix 1 back).device (binaryData z) t (member && !back)

#guard four (q := 9) (r := 2) [8] [8,0,1,7] [1] [0,1]
#guard four (q := 1) (r := 5) [0] [] [2] [2,3,2]
#guard four (q := 0) (r := 0) [] [] [] []
#guard compare true false
#guard compare true true
#guard compare false false
#guard compare false true

end ATL.Checks.RelationStackField
