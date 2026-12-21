import ATL.Encoding.RelationChoiceBoot

/-! Win and Lose are existential with one move each. Only the right
Lose base sets the first label bit. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.Terminal
open ATL.Complexity ClaimGame Vertex Rows

variable {n a H : Nat}

def state (n a H : Nat) (loss : Bool) : Node n a H := if loss then .lose else .win

def sole (n a H : Nat) (loss : Bool) : Choice (state n a H loss) := by
  cases loss <;> exact ()

def sourceId (n a H : Nat) (loss : Bool) (j : Fin 3) :=
  let s := state n a H loss
  (numberedVertices n a H).encode
    (if j = 0 then base s false else if j = 1 then base s true else ask s none)

def start (loss : Bool) := if loss then 6 else 3

theorem source_val (n a H : Nat) (loss : Bool) (j : Fin 3) :
    (sourceId n a H loss j).val = start loss + j.val := by
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  cases loss <;> rcases this with rfl | rfl | rfl <;> rfl

theorem tag_val (n a H : Nat) (loss : Bool) :
    ((tags n a H).encode ⟨state n a H loss,sole n a H loss⟩).val =
      rootCount n a H + loss.toNat := by
  unfold tags
  dsimp only
  erw [Root.cast_val _ _ (by rfl),Root.cast_val _ _ (by exact Nat.add_assoc _ _ _)]
  cases loss <;> rfl

def target (n a H : Nat) (loss question : Bool) :=
  let s := state n a H loss
  let i := sole n a H loss
  (numberedVertices n a H).encode (if question then ask s (some i) else pin s i false)

theorem target_val (n a H : Nat) (loss question : Bool) :
    (target n a H loss question).val = stateCount n a H * 3 +
      (3*(rootCount n a H + loss.toNat) + if question then 2 else 0) := by
  cases question <;>
    change stateCount n a H * 3 + (3 * ((tags n a H).encode
      ⟨state n a H loss,sole n a H loss⟩).val + _) = _ <;>
    rw [tag_val] <;> rfl

def fields (n a H : Nat) (loss : Bool) (j : Fin 3) :=
  ((loss && j == 1) :: List.replicate (entryCount n a H) false) ++
    putHeader (if j = 0 then 2 else 1) [] ++
    (if j = 0 then dest (sourceId n a H loss 2) else []) ++
    dest (target n a H loss (decide (j ≠ 2)))

variable (M : Machine n a) (B : ClaimGame.Board n a H)

theorem base_label (b : Bool) :
    (Vector.ofFn (color (tags n a H) (b,none))).toList =
      b :: List.replicate (entryCount n a H) false := by
  rw [Vector.toList_ofFn,List.ofFn_succ]
  change b :: (List.ofFn fun _ : Fin (entryCount n a H) => false) = _
  congr 1
  simpa only [List.length_ofFn,List.finRange,List.map_ofFn,Function.comp_def] using
    (List.map_const' (l := List.finRange (entryCount n a H)) (b := false))

theorem labels (loss : Bool) (j : Fin 3) :
    ((sideGraph M B false).labels (sourceId n a H loss j)).toList =
      (loss && j == 1) :: List.replicate (entryCount n a H) false := by
  simp only [sourceId,sideGraph,graph,Numbering.decode_encode]
  rw [← base_label (n := n) (a := a) (H := H)]
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  cases loss <;> rcases this with rfl | rfl | rfl <;> rfl

theorem edges (loss : Bool) (j : Fin 3) :
    (sideGraph M B false).next (sourceId n a H loss j) =
      (if j = 0 then [sourceId n a H loss 2] else []) ++
        [target n a H loss (decide (j ≠ 2))] := by
  simp only [sourceId,sideGraph,graph,Numbering.decode_encode]
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  cases loss <;> rcases this with rfl | rfl | rfl <;> rfl

theorem row_eq (loss : Bool) (j : Fin 3) :
    row (sideGraph M B false) (sourceId n a H loss j) = fields n a H loss j := by
  rw [row,labels,edges,fields]
  by_cases e : j = 0 <;> simp [e,List.append_assoc]

def triple (n a H : Nat) (loss : Bool) :=
  fields n a H loss 0 ++ fields n a H loss 1 ++ fields n a H loss 2

theorem peel {q m : Nat} (i : Fin q) (e : i.val = m) :
    (List.finRange q).drop m = i :: (List.finRange q).drop (m+1) := by
  subst m
  rw [List.drop_eq_getElem_cons (by rw [List.length_finRange]; exact i.isLt),
    List.getElem_finRange]
  rfl

theorem table (loss : Bool) :
    let f := row (sideGraph M B false)
    let xs := List.finRange (vertexCount n a H)
    (xs.drop (start loss)).flatMap f =
      triple n a H loss ++ (xs.drop (start loss+3)).flatMap f := by
  intro f xs
  unfold xs f
  have e (j : Fin 3) := peel _ (source_val n a H loss j)
  erw [show (List.finRange (vertexCount n a H)).drop (start loss) = _ from e 0,
    List.flatMap_cons, row_eq]
  erw [show (List.finRange (vertexCount n a H)).drop (start loss + 1) = _ from e 1,
    List.flatMap_cons, row_eq]
  erw [show (List.finRange (vertexCount n a H)).drop (start loss + 2) = _ from e 2,
    List.flatMap_cons, row_eq]
  simp only [triple,List.append_assoc]
  rfl

def written (n a H : Nat) :=
  Root.written n a H ++ (triple n a H false ++ triple n a H true)

def rest :=
  let X := sideGraph M B false
  let Y := sideGraph M B true
  ((List.finRange (vertexCount n a H)).drop 9).flatMap (row X) ++ [true] ++
    putHeader (vertexCount n a H) [] ++ putIndex Y.start [] ++ Preamble.table Y

theorem split : output M B = written n a H ++ rest M B := by
  rw [Root.split,Root.suffix]
  have x := table M B false
  have y := table M B true
  simp only [start,Bool.false_eq_true,if_false,if_true] at x y
  rw [x,y]
  simp only [written,Root.written,rest,List.append_assoc]

end ATL.Encoding.Listed.Relation.ChoiceGraph.Terminal
