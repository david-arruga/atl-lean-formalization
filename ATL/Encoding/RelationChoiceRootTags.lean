import ATL.Encoding.RelationChoiceDynamic

/-! All root tags in canonical order, including both pins and the
full indexed question at each position. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.RootTags
open ATL.Complexity ClaimGame Vertex Rows
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open ClaimGame.Stream OutputLoop LiveTarget
variable {n a H k c : Nat} {w : Word} {t : Tape}
local notation "D" => deadline k w.length
local notation "W" => widthAt c w
local notation "I" => (0 : Position w)
local notation "L" => offset c 3 w
local notation "G" => offset c 4 w
local notation "J" => offset c 5 w
open StateCount IndexedRepeat HardAtomPrint Addressed
open StateRows RootSuccessors
open Questions NestedAddress
local notation "P" => offset c 6 w

def ids (n a H : Nat) :=
  (List.finRange (rootCount n a H)).flatMap (Questions.triple (n := n) (a := a) (H := H))

def stop (n a H : Nat) := tagStart n a H + rootCount n a H * 3

theorem interval (n a H : Nat) :
    (ids n a H).map Fin.val = List.range' (tagStart n a H) (rootCount n a H*3) := by
  rw [ids,List.map_flatMap]
  simp only [Questions.triple_eq]
  exact ClaimRows.blocks _ _ _

theorem schedule (n a H : Nat) :
    let xs := List.finRange (vertexCount n a H)
    xs.drop (tagStart n a H) = ids n a H ++ xs.drop (stop n a H) := by
  intro xs
  apply ClaimRows.same_ids
  unfold xs
  rw [List.map_append,interval,drop_eq,drop_eq,stop,List.range'_append_1]
  unfold vertexCount tagStart entryCount
  congr 1
  omega

variable (M : Machine n a) (B : ClaimGame.Board n a H)

def chunk (r : Circular.Index H) :=
  (List.finRange (3+a)).flatMap fun x => (List.finRange n).flatMap fun y =>
    (Questions.triple (n := n) (a := a) (H := H) (moveId r x y)).flatMap
      (Rows.row (sideGraph M B false))

def code (k : Nat) :=
  series (fun x => series (dynamicThree M k x) (List.finRange n)) (List.finRange (3+a))

theorem groups (cap : Root.Fits n a c k w) (board : ClaimGame.Board n a D) :
    Groups c k w (code M k) 0 (chunk M board) := by
  intro i x h
  unfold code chunk
  apply series_run
  intro s
  apply series_run
  exact dynamic_three M cap board i h s

def block := (ids n a H).flatMap (Rows.row (sideGraph M B false))

def emit (k : Nat) := NestedAddress.scan (code M k) (RootLoop.test k)

theorem block_run (cap : Root.Fits n a c k w) (h : Saved c k w t 0 0)
    (board : ClaimGame.Board n a D) :
    Call I P (emit M k) t t true (block M board) := by
  rw [block,ids,List.flatMap_assoc,in_order n a D]
  exact scan_run (groups M cap board) (RootLoop.width_boundary cap.old) h

def written := StateRows.written n a H ++ block M B

def rest :=
  let X := sideGraph M B false
  let Y := sideGraph M B true
  ((List.finRange (vertexCount n a H)).drop (stop n a H)).flatMap (Rows.row X) ++
    [true] ++ putHeader (vertexCount n a H) [] ++ putIndex Y.start [] ++ Preamble.table Y

theorem split : output M B = written M B ++ rest M B := by
  rw [StateRows.split,StateRows.rest,schedule n a H,List.flatMap_append]
  simp only [written,block,rest,List.append_assoc]

end ATL.Encoding.Listed.Relation.ChoiceGraph.RootTags
