import ATL.Encoding.RelationChoiceStream
import ATL.Complexity.RootSuccessors

/-! The three root rows precede the terminal rows. The first two send
indexed questions, the third sends left pins in the same tag order. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.Root
open ATL.Complexity ClaimGame Vertex Rows

variable {n a H : Nat}

private theorem cast_val {α : Type} {m k : Nat} {e : Numbering α m = Numbering α k}
    (c : Numbering α k) (v : α) (h : m = k) :
    ((e.mpr c).encode v).val = (c.encode v).val := by subst k; rfl

theorem tag_id (i : Fin (rootCount n a H)) :
    ((tags n a H).encode ⟨.root,(ClaimGame.choices .root).decode i⟩).val = i.val := by
  unfold tags
  dsimp only
  erw [cast_val _ _ (by rfl),cast_val _ _ (by exact Nat.add_assoc _ _ _)]
  change ((ClaimGame.choices (Node.root : Node n a H)).encode
    ((ClaimGame.choices .root).decode i)).val = _
  erw [Numbering.encode_decode]

def target (question : Bool) (i : Fin (rootCount n a H)) : Fin (vertexCount n a H) :=
  let j := (ClaimGame.choices (Node.root : Node n a H)).decode i
  (numberedVertices n a H).encode (if question then ask .root (some j) else pin .root j false)

theorem target_val (question : Bool) (i : Fin (rootCount n a H)) :
    (target (n := n) (a := a) (H := H) question i).val =
      stateCount n a H * 3 + (3*i.val + if question then 2 else 0) := by
  cases question <;>
    change stateCount n a H * 3 + (3 * ((tags n a H).encode
      ⟨.root,(ClaimGame.choices .root).decode i⟩).val + _) = _ <;>
    rw [tag_id] <;> rfl

def extra (n a H : Nat) := (numberedVertices n a H).encode (ask .root none)
theorem extra_val (n a H : Nat) : (extra n a H).val = 2 := rfl

def destinations (n a H : Nat) (question : Bool) :=
  (List.finRange (rootCount n a H)).flatMap fun i =>
    dest (target (n := n) (a := a) (H := H) question i)

def fields (n a H : Nat) (first question : Bool) :=
  List.replicate (entryCount n a H + 1) false ++
    putHeader (rootCount n a H + if first then 1 else 0) [] ++
    (if first then dest (extra n a H) else []) ++ destinations n a H question

def point (n a H : Nat) (j : Fin 3) : Point n a H :=
  if j = 0 then base .root false else if j = 1 then base .root true else ask .root none

theorem point_val (n a H : Nat) (j : Fin 3) :
    ((numberedVertices n a H).encode (point n a H j)).val = j.val := by
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

variable (M : Machine n a) (B : ClaimGame.Board n a H)

theorem neutral (j : Fin 3) :
    ((sideGraph M B false).labels ((numberedVertices n a H).encode (point n a H j))).toList =
      List.replicate (entryCount n a H + 1) false := by
  change (Vector.ofFn (color (tags n a H) (label (arena M B)
    ((numberedVertices n a H).decode ((numberedVertices n a H).encode (point n a H j)))))).toList = _
  rw [Numbering.decode_encode,Vector.toList_ofFn]
  have e : label (arena M B) (point n a H j) = (false,none) := by
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  have f : color (tags n a H) (false,none) = fun _ => false := by
    funext ⟨i,h⟩
    cases i <;> rfl
  rw [e,f]
  simpa only [List.length_ofFn,List.finRange,List.map_ofFn,Function.comp_def] using
    (List.map_const' (l := List.finRange (entryCount n a H+1)) (b := false))

theorem next_eq (j : Fin 3) :
    (sideGraph M B false).next ((numberedVertices n a H).encode (point n a H j)) =
      (if j = 0 then [extra n a H] else []) ++
        (List.finRange (rootCount n a H)).map
          (target (n := n) (a := a) (H := H) (decide (j ≠ 2))) := by
  change (neighbours (arena M B) ClaimGame.choices
    ((numberedVertices n a H).decode ((numberedVertices n a H).encode (point n a H j)))).map _ = _
  rw [Numbering.decode_encode]
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl <;>
    simp [extra,point,neighbours,arena,owner,offers,List.finRange,List.map_ofFn] <;> rfl

theorem row_eq (j : Fin 3) :
    row (sideGraph M B false) ((numberedVertices n a H).encode (point n a H j)) =
      fields n a H (decide (j = 0)) (decide (j ≠ 2)) := by
  rw [row,neutral,next_eq,fields,destinations,List.length_append,List.length_map,
    List.length_finRange,List.flatMap_append,List.flatMap_map]
  by_cases e : j = 0 <;> simp [e,List.append_assoc,Nat.add_comm]


private theorem heads {q : Nat} (f : Fin 3 → Fin q) (e : ∀ i, (f i).val = i.val) :
    List.finRange q = f 0 :: f 1 :: f 2 :: (List.finRange q).drop 3 := by
  have large := (f 2).isLt
  rw [e] at large
  match q with
  | 0 | 1 | 2 => omega
  | m+3 =>
    have a : f 0 = 0 := Fin.ext (e 0)
    have b : f 1 = (0 : Fin (m+2)).succ := Fin.ext (e 1)
    have c : f 2 = (0 : Fin (m+1)).succ.succ := Fin.ext (e 2)
    rw [a,b,c,List.finRange_succ,List.finRange_succ,List.finRange_succ]
    rfl

def block (n a H : Nat) :=
  fields n a H true true ++ fields n a H false true ++ fields n a H false false

def suffix :=
  let X := sideGraph M B false
  let Y := sideGraph M B true
  ((List.finRange (vertexCount n a H)).drop 3).flatMap (row X) ++ [true] ++
    putHeader (vertexCount n a H) [] ++ putIndex Y.start [] ++ Preamble.table Y

theorem split :
    output M B = Preamble.bits n a H ++ block n a H ++ suffix M B := by
  have order := heads _ (point_val n a H)
  rw [Preamble.split,Preamble.rest,table_eq]
  rw [order,List.flatMap_cons,List.flatMap_cons,List.flatMap_cons,row_eq,row_eq,row_eq]
  simp only [block,suffix,List.append_assoc]
  rfl

theorem take : (output M B).take (Preamble.cut n a H + (block n a H).length) =
    Preamble.bits n a H ++ block n a H := by
  rw [split,← Preamble.bits_length,← List.length_append,
    List.take_append_of_le_length (Nat.le_refl _),List.take_length]

end ATL.Encoding.Listed.Relation.ChoiceGraph.Root
