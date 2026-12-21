import ATL.Encoding.RelationChoiceFirst

/-! Extend the exact physical prefix through every tag of the
first circular address, including each indexed question. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.Questions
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

def triple (u : Fin (rootCount n a H)) :=
  let s := root n a H
  let i := (ClaimGame.choices s).decode u
  [Pins.source s i false,Pins.source s i true,source s u]

theorem triple_eq (u : Fin (rootCount n a H)) :
    (triple (n := n) (a := a) (H := H) u).map Fin.val =
      List.range' (tagStart n a H+3*u.val) 3 := by
  simp only [triple,List.map_cons,List.map_nil,Pins.source_val,root]
  erw [source_val,tagId,Root.tag_id]
  simp [List.range',Nat.add_assoc]

def selected (n a H : Nat) :=
  (List.finRange (3+a)).flatMap fun x => (List.finRange n).map (atZero (H := H) (a := a) x)

theorem selected_eq (n a H : Nat) :
    (selected n a H).map Fin.val = List.range' 0 ((3+a)*n) := by
  simp only [selected,List.map_flatMap,List.map_map,Function.comp_def,atZero,move_number,
    Nat.mul_zero,Nat.zero_add,ClaimRows.consecutive_map]
  simpa only [Nat.zero_add] using ClaimRows.blocks 0 (3+a) n

def indices (n a H : Nat) :=
  (selected n a H).flatMap (triple (n := n) (a := a) (H := H))

def cut (n a H : Nat) := tagStart n a H + (3+a)*n*3

theorem interval (n a H : Nat) :
    (indices n a H).map Fin.val = List.range' (tagStart n a H) ((3+a)*n*3) := by
  rw [indices,List.map_flatMap]
  simp only [triple_eq]
  have e := ClaimRows.blocks (tagStart n a H) ((3+a)*n) 3
  have full : (List.finRange ((3+a)*n)).map Fin.val = List.range' 0 ((3+a)*n) := by
    simpa using (ClaimRows.consecutive_map (m := (3+a)*n) 0)
  rw [← selected_eq] at full
  have changeIndices := congrArg (List.flatMap (fun x => List.range' (tagStart n a H+3*x) 3)) full
  rw [List.flatMap_map,List.flatMap_map] at changeIndices
  exact changeIndices.symm.trans e

theorem schedule (n a H : Nat) :
    let xs := List.finRange (vertexCount n a H)
    xs.drop (tagStart n a H) = indices n a H ++ xs.drop (cut n a H) := by
  intro xs
  apply ClaimRows.same_ids
  unfold xs
  rw [List.map_append,interval,drop_eq,drop_eq,cut,List.range'_append_1]
  have le : (3+a)*n ≤ rootCount n a H := Nat.le_mul_of_pos_left _ (PairTraversal.width_pos _)
  unfold vertexCount tagStart entryCount
  congr 1
  omega

variable (M : Machine n a) (B : ClaimGame.Board n a H)

def emitThree (k : Nat) (x : Fin (3+a)) (y : Fin n) :=
  let p := Pins.rootBand (a := a) x y
  let pinCode := fun b => Pins.writePin n a k p (Pins.rootAddress M x y b)
  HardAtomPrint.seq (pinCode false) (HardAtomPrint.seq (pinCode true) (askFirst (a := a) k x y))

theorem three_run (cap : Root.Fits n a c k w) (bank : Bank c k w t 0)
    (board : ClaimGame.Board n a D) (x : Fin (3+a)) (y : Fin n) :
    Call I J (emitThree M k x y) t t true
      ((triple (n := n) (a := a) (H := D) (atZero x y)).flatMap
        (Rows.row (sideGraph M board false))) := by
  simp only [triple,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have pinCode := Pins.root_run M cap board ⟨0,PairTraversal.width_pos D⟩ bank x y
  exact seq_run (pinCode false) (seq_run (pinCode true) (ask_run M board cap bank x y))

def code (k : Nat) :=
  series (fun x => series (emitThree M k x) (List.finRange n)) (List.finRange (3+a))

def block := (indices n a H).flatMap (Rows.row (sideGraph M B false))

theorem block_run (cap : Root.Fits n a c k w) (bank : Bank c k w t 0)
    (board : ClaimGame.Board n a D) :
    Call I J (code M k) t t true (block M board) := by
  simp only [block,indices,selected,List.flatMap_assoc,List.flatMap_map]
  unfold code
  apply series_run
  intro x
  apply series_run
  exact three_run M cap bank board x

def written := StateRows.written n a H ++ block M B

def rest :=
  let X := sideGraph M B false
  let Y := sideGraph M B true
  ((List.finRange (vertexCount n a H)).drop (cut n a H)).flatMap (Rows.row X) ++
    [true] ++ putHeader (vertexCount n a H) [] ++ putIndex Y.start [] ++ Preamble.table Y

theorem split : output M B = written M B ++ rest M B := by
  rw [StateRows.split,StateRows.rest,schedule n a H,List.flatMap_append]
  simp only [written,block,rest,List.append_assoc]

def machine (c k : Nat) := (StateRows.machine n a c k).chain (code M k).runOn

theorem complete (k : Nat) :
    ∃ c : Nat, ∀ w : Word, Root.Fits n a c k w ∧
      ∀ board : ClaimGame.Board n a (deadline k w.length),
        Root.Printed (machine M c k) c k w (written M board) := by
  obtain ⟨c,all⟩ := StateRows.complete n a k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,h⟩ := all w
  exact ⟨cap,fun board => h.append (fun bank => block_run M cap bank board)⟩

theorem prefix_space (k : Nat) :
    LogSpaceMap (fun w => (reductionWord M k w).take
      (written M (M.circle (height k w) w)).length) := by
  obtain ⟨c,all⟩ := complete M k
  apply Root.logSpace (k := k)
  refine ⟨c,_,machine M c k,fun w => ?_⟩
  rw [reductionWord,split,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
  exact (all w).2 _

end ATL.Encoding.Listed.Relation.ChoiceGraph.Questions
