import ATL.Encoding.RelationChoiceLoops

/-! The two schedules occupy precisely the rows from vertex nine to
the beginning of the tag block, including unused vertices. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows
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
open Addressed HardAtomPrint

def expand (i : StateId n a H) :=
  (List.finRange 3).map (idAt ((states n a H).decode i))

theorem expand_eq (i : StateId n a H) : (expand i).map Fin.val = List.range' (3*i.val) 3 := by
  simp only [expand,List.map_map,Function.comp_def,id_val,Numbering.encode_decode]
  exact ClaimRows.consecutive_map _

def indices (n a H : Nat) :=
  (ClaimRows.indices n a H ++ ChallengeRows.indices n a H).flatMap
    (expand (n := n) (a := a) (H := H))

theorem triples (s m : Nat) :
    (List.range' s m).flatMap (fun x => List.range' (3*x) 3) =
      List.range' (3*s) (m*3) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range'_1_concat,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,ih,Nat.mul_add,Nat.mul_comm 3 m,List.range'_append_1,Nat.succ_mul m 3]

theorem interval (n a H : Nat) :
    (indices n a H).map Fin.val =
      List.range' 9 ((claims n a H + challenges n a H)*3) := by
  rw [indices,List.map_flatMap]
  simp only [expand_eq]
  have e := triples 3 (claims n a H + challenges n a H)
  rw [← List.range'_append_1,← ClaimRows.interval,← ChallengeRows.start.eq_def,
    ← ChallengeRows.interval,← List.map_append,List.flatMap_map] at e
  exact e

theorem drop_eq (q i : Nat) :
    ((List.finRange q).drop i).map Fin.val = List.range' i (q-i) := by
  have full : (List.finRange q).map Fin.val = List.range' 0 q := by
    simpa using (ClaimRows.consecutive_map (m := q) 0)
  rw [List.map_drop,full,List.drop_range',Nat.mul_one,Nat.zero_add]

def tagStart (n a H : Nat) := stateCount n a H * 3

theorem schedule (n a H : Nat) :
    let xs := List.finRange (vertexCount n a H)
    xs.drop 9 = indices n a H ++ xs.drop (tagStart n a H) := by
  intro xs
  apply ClaimRows.same_ids
  unfold xs
  rw [List.map_append,interval,drop_eq,drop_eq]
  have e : tagStart n a H = 9 + (claims n a H + challenges n a H)*3 := by
    unfold tagStart stateCount
    omega
  have big : tagStart n a H ≤ vertexCount n a H := Nat.le_add_right ..
  rw [e,List.range'_append_1]
  congr 1
  omega

variable (M : Machine n a) (B : ClaimGame.Board n a H)

theorem expand_row (s : Node n a H) (safe : s ≠ .lose) :
    (expand (n := n) (a := a) (H := H) ((states n a H).encode s)).flatMap
      (Rows.row (sideGraph M B false)) = triple s (owner s == 1) := by
  rw [expand,Numbering.decode_encode,List.flatMap_map,triple]
  exact congrArg (fun f => (List.finRange 3).flatMap f) (funext (row_eq M B s safe))

theorem canonical :
    (indices n a H).flatMap (Rows.row (sideGraph M B false)) = block n a H := by
  rw [indices,List.flatMap_assoc,List.flatMap_append,block]
  congr 1
  · rw [ClaimRows.indices,List.flatMap_assoc]
    apply congrArg (fun f => (List.finRange (PairTraversal.count H)).flatMap f)
    funext q
    rw [List.flatMap_map,claimGroup]
    apply congrArg (fun f => (List.finRange (cellCount n a)).flatMap f)
    funext x
    exact expand_row M B (claim q x) (by simp [claim])
  · rw [ChallengeRows.indices,List.flatMap_assoc]
    apply congrArg (fun f => (List.finRange (ChallengeRows.count H)).flatMap f)
    funext q
    rw [List.flatMap_map,challengeGroup]
    apply congrArg (fun f => (List.finRange (tripleCount n a)).flatMap f)
    funext x
    exact expand_row M B (challenge q x) (by simp [challenge])

def written (n a H : Nat) := Terminal.written n a H ++ block n a H

def rest :=
  let X := sideGraph M B false
  let Y := sideGraph M B true
  ((List.finRange (vertexCount n a H)).drop (tagStart n a H)).flatMap (Rows.row X) ++
    [true] ++ putHeader (vertexCount n a H) [] ++ putIndex Y.start [] ++ Preamble.table Y

theorem split : output M B = written n a H ++ rest M B := by
  rw [Terminal.split,Terminal.rest,schedule n a H,List.flatMap_append,canonical]
  simp only [written,rest,List.append_assoc]

def machine (n a c k : Nat) := (Terminal.machine n a c k).chain (code n a k).runOn

theorem complete (n a k : Nat) :
    ∃ c : Nat, ∀ w : Word, Root.Fits n a c k w ∧
      Root.Printed (machine n a c k) c k w (written n a (deadline k w.length)) := by
  obtain ⟨c,all⟩ := Terminal.complete n a k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,h⟩ := all w
  exact ⟨cap,h.append (block_run cap)⟩

theorem prefix_space (k : Nat) :
    LogSpaceMap (fun w => (reductionWord M k w).take (written n a (height k w)).length) := by
  obtain ⟨c,all⟩ := complete n a k
  apply Root.logSpace (k := k)
  refine ⟨c,_,machine n a c k,fun w => ?_⟩
  rw [reductionWord,split,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
  exact (all w).2

end ATL.Encoding.Listed.Relation.ChoiceGraph.StateRows
