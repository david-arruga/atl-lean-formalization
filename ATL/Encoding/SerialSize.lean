import ATL.Encoding.SerialComparison

namespace ATL.Encoding.Listed.Serial
open ATL.Encoding.Listed.Relation
variable {p : Block.Positive} {q r : Nat}


variable (X : Graph p q) (Y : Graph p r)

def row (s : Fin q) := (X.labels s).toList ++ (Field.dest q).list.bits (X.next s)

def adjacency :=
  Field.positive.bits (source (board X)).states ++
    ((Field.dest q).bits X.start ++ (List.finRange q).flatMap (row X))

def input := Field.positive.bits p ++ (adjacency X ++ adjacency Y)

def count := ((List.finRange q).map fun s => (X.next s).length).sum

theorem row_size (s : Fin q) :
    (row X s).length = p.val+1+(X.next s).length*(1+indexWidth q) := by
  rw [row,List.length_append,Vector.length_toList,Wire.proposal_length,Nat.add_assoc]

theorem adjacency_size :
    (adjacency X).length = q+1 + indexWidth q + q*(p.val+1) + count X*(1+indexWidth q) := by
  have aux (ss : List (Fin q)) :
      (ss.flatMap (row X)).length = ss.length*(p.val+1) +
        (ss.map fun s => (X.next s).length).sum*(1+indexWidth q) := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      rw [List.flatMap_cons,List.length_append,row_size,ih,List.length_cons,Nat.succ_mul,
        List.map_cons,List.sum_cons,Nat.add_mul]
      omega
  simp only [adjacency,List.length_append,Field.positive,Block.positive,putHeader_length,
    Field.dest,Block.index,putIndex_length,List.length_nil,aux,List.length_finRange,
    count,show (source (board X)).states.val = q by rfl]
  omega

theorem totals :
    (source (board X)).menuEntries = count X ∧
    (source (board X)).memberships = count X := by
  constructor
  · apply congrArg List.sum
    apply List.map_congr_left
    intro s _
    change (List.map (fun t => [t]) (X.next s)).length + 0 = _
    simp
  · apply congrArg List.sum
    apply List.map_congr_left
    intro s _
    change mass ((X.next s).map fun t => [t]) + 0 = _
    simp [mass,List.map_map,Function.comp_def,List.map_const',List.sum_replicate_nat]

theorem overhead : body (board X) = (adjacency X).length + 2*count X := by
  rw [body,adjacency_size,(totals X).1,(totals X).2]
  change q+1+indexWidth q+q*(p.val+1)+2*count X+_ = _
  omega

theorem pair_size :
    (pair.bits (instanceOf X Y)).length = (input X Y).length + 3 + 2*(count X+count Y) := by
  rw [Relation.length]
  change 1+1+(p.val+1)+body (board X)+1+body (board Y) = _
  rw [overhead,overhead,input,List.length_append,List.length_append]
  simp only [Field.positive,Block.positive,putHeader_length,List.length_nil]
  omega

theorem linear :
    (pair.bits (instanceOf X Y)).length ≤ 3*(input X Y).length + 3 := by
  rw [pair_size,input,List.length_append,List.length_append,adjacency_size,adjacency_size,
    Nat.mul_add (count X),Nat.mul_add (count Y),Nat.mul_one,Nat.mul_one]
  omega

end ATL.Encoding.Listed.Serial
