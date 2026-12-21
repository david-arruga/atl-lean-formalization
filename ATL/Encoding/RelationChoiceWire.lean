import ATL.Encoding.RelationChoiceHeaders

/-! The one-player wire format factors into a label, a menu count and
one unary singleton size followed by a fixed-width index per edge. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph
open ATL.Complexity ClaimGame

namespace Rows
variable {p : Block.Positive} {q : Nat}

def dest (i : Fin q) := putHeader 1 [] ++ putIndex i []

def row (X : Serial.Graph p q) (i : Fin q) :=
  (X.labels i).toList ++ (putHeader (X.next i).length [] ++ (X.next i).flatMap dest)

theorem table_eq (X : Serial.Graph p q) :
    Preamble.table X = (List.finRange q).flatMap (row X) := by
  change (List.finRange q).flatMap (fun i =>
    (X.labels i).toList ++ ((List.finRange 1).flatMap fun _ =>
      putHeader ((X.next i).map (fun j => [j])).length [] ++
        ((X.next i).map (fun j => [j])).flatMap (Field.dest q).list.bits)) = _
  rw [show List.finRange 1 = [0] from rfl]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_map,List.flatMap_map,
    Field.list,Field.count,Field.dest,Block.index,List.length_cons,
    List.length_nil]
  rfl

theorem row_length (X : Serial.Graph p q) (i : Fin q) :
    (row X i).length = p.val + 1 + (X.next i).length*(3+indexWidth q) := by
  have aux (l : List (Fin q)) :
      (l.flatMap dest).length = l.length * (2+indexWidth q) := by
    induction l with
    | nil => simp
    | cons j js ih =>
      rw [List.flatMap_cons,List.length_append,ih,dest,List.length_append,putHeader_length,
        putIndex_length,List.length_cons,Nat.succ_mul]
      simp only [List.length_nil]
      omega
  rw [row,List.length_append,List.length_append,putHeader_length,Vector.length_toList,aux]
  simp only [List.length_nil,Nat.mul_add]
  omega

end Rows

end ATL.Encoding.Listed.Relation.ChoiceGraph
