import ATL.Encoding.FlatEval

/-! Absolute addresses for the successor fields of a decoded word. The
prefix length is a specification of where a sequential scan must stop. -/
namespace ATL.Encoding.WordAddress
open Block ProfileRank FlatTable

variable (x : GameInput)
local notation "Q" => x.states.val

def directoryBits (s : Fin Q) :=
  x.atoms.val + ((List.finRange x.players.val).map fun i => ((x.rows s).menus i).val+1).sum

def start (s : Fin Q) :=
  x.players.val+1 + (x.atoms.val+1) + (Q+1) + indexWidth Q +
    (((List.finRange Q).take s.val).map fun i => (x.rows i).size).sum + directoryBits x s

def address (s : Fin Q) (j : Joint (x.rows s).menus) :=
  start x s + offset Q (x.rows s).menus j

theorem split (s : Fin Q) :
    ∃ a b : Word, encodeGame x =
      a ++ ((tableBlock Q (x.rows s).menus).bits (x.rows s).next ++ b) ∧
      a.length = start x s := by
  let row := fun i => (x.rows i).bits
  let left := (List.finRange Q).take s.val
  let right := (List.finRange Q).drop (s.val+1)
  have e : List.finRange Q = left ++ s :: right := by
    have lt : s.val < (List.finRange Q).length := by simp
    have h := (List.take_append_drop s.val (List.finRange Q)).symm
    rw [List.drop_eq_getElem_cons lt,List.getElem_finRange] at h
    exact h
  let front := positive.bits x.players ++ positive.bits x.atoms ++ positive.bits x.states ++
    (index Q).bits x.start
  let fields := (x.rows s).labels.toList ++ (positive.seq x.players.val).bits (x.rows s).menus
  refine ⟨front ++ left.flatMap row ++ fields,right.flatMap row ++ putTree x.formula [],?_,?_⟩
  · rw [encodeGame,seq_bits,e,List.flatMap_append,List.flatMap_cons]
    simp only [front,fields,row,rowBlock,GameRow.bits,List.append_assoc]
  · have l : (left.flatMap row).length = (left.map fun i => (x.rows i).size).sum := by
      simp only [List.length_flatMap,row,GameRow.bits_length]
    rw [List.length_append,List.length_append,l]
    simp only [front,fields,List.length_append,Vector.length_toList,seq_length,
      positive,putHeader_length,index,putIndex_length,List.length_nil,Nat.add_zero,
      start,directoryBits,left]

theorem range (s : Fin Q) (j : Joint (x.rows s).menus) :
    address x s j + indexWidth Q ≤ (encodeGame x).length := by
  obtain ⟨a,b,e,h⟩ := split x s
  rw [address,e,List.length_append,List.length_append,h,tableBlock_length]
  have := in_range Q (x.rows s).menus j
  omega

theorem read {w : Word} (h : decodeGame w = some x) (s : Fin Q)
    (j : Joint (x.rows s).menus) :
    (readIndex Q (w.drop (address x s j))).map Prod.fst = some ((x.rows s).next j) := by
  obtain ⟨a,b,e,len⟩ := split x s
  rw [(decodeGame_iff ..).mp h,e,address,← len,← List.drop_drop,List.drop_left]
  exact lookup_eq ..

end ATL.Encoding.WordAddress
