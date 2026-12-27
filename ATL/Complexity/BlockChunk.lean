import ATL.Complexity.BlockText

/-! Extract the original coalition mask verbatim. Atom indices
determine the offset of their own bit in the expanded block. -/
namespace ATL.Complexity.BlockWriter
open Encoding ATL.Block ATL.Block.Input ATSPromise ATSPromise.Syntax
open Marker (negBits orBits)
variable {k p : Nat}

def field (k : Nat) (w : Word) := (w.drop 3).take k
open Classical in
noncomputable def piece (k p : Nat) (w : Word) := andLeft (start k) ++
  (if tagAt false false false w then
    copies (2*Destination.decodedValue p (w.drop 3)+3) (x (blank k)) ++ atom
  else if tagAt false false true w then negBits
  else if tagAt false true false w then orBits
  else if tagAt false true true w then copies (width p) (x (field k w))
  else if tagAt true false false w then g (field k w) ++ implies (start k)
  else u (field k w) ++ implies (start k))

theorem payload (f : InputFormula k p) (r : Word) :
    (FlatSAT.windows f r).flatMap (piece k p) = text (Input.map f) := by
  induction f generalizing r with
  | atom i =>
    rw [FlatSAT.windows,List.flatMap_cons,Input.map,conj,headText,repeated,zeros]
    have e : (putTree (InputFormula.atom (k:=k) i) r).drop 3 = putIndex i r := rfl
    simp only [piece,e,ATSCell.indexValue,slot,List.flatMap_nil,List.append_nil]
    simp [tagAt,putTree]; rfl
  | neg f ih =>
    rw [FlatSAT.windows,List.flatMap_cons,ih,Input.map,conj,headText,neg]
    simp [piece,tagAt,putTree,List.append_assoc]
  | disj f h ih jh =>
    rw [FlatSAT.windows,List.flatMap_cons,List.flatMap_append,ih,jh,Input.map,conj,headText,disj]
    simp [piece,tagAt,putTree,List.append_assoc]
  | next c f ih =>
    rw [FlatSAT.windows,List.flatMap_cons,ih,Input.map,conj,headText,repeated]
    simp [piece,tagAt,putTree,field,List.append_assoc,List.drop_succ_cons]
  | always c f ih =>
    rw [FlatSAT.windows,List.flatMap_cons,ih,Input.map,conj,headText,alwaysBits,imp,headText]
    simp [piece,tagAt,putTree,field,List.append_assoc,List.drop_succ_cons]
  | «until» c f h ih jh =>
    rw [FlatSAT.windows,List.flatMap_cons,List.flatMap_append,ih,jh,Input.map,conj,headText,
      untilBits,imp,headText]
    simp [piece,tagAt,putTree,field,List.append_assoc,List.drop_succ_cons]

end ATL.Complexity.BlockWriter
