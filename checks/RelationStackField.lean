import checks.RelationStackBoth
import ATL.Encoding.RelationStackField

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

end ATL.Checks.RelationStackField
