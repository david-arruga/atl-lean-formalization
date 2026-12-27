import ATL.Complexity.ATSPrintIndexFlat
import ATL.Complexity.ATSPrintIndexTables

/-! Eliminating position lookups while traversing the retained
input. Starting at zero, increment the candidate ordinal on both
branches. A rejected candidate contributes no bits. -/
namespace ATL.Complexity.ATSPrintIndex.Flat
open Encoding

def emit (i : Nat) := unary (16*i) ++ lastAddress

variable {α : Type}

def visit (test : α → Bool) (xs : List α) (i : Nat) :=
  (xs.zipIdx i).flatMap fun p => if test p.1 then emit p.2 else []

theorem visit_cons (test : α → Bool) (x : α) (xs : List α) (i : Nat) :
    visit test (x :: xs) i =
      (if test x then emit i else []) ++ visit test xs (i+1) := by
  rw [visit,List.zipIdx_cons,List.flatMap_cons]
  rfl

theorem enumerate (xs : List α) :
    ((List.finRange xs.length).zip xs).map (fun p => (p.2,p.1.val)) = xs.zipIdx := by
  apply List.ext_getElem
  · simp
  · intro j h l
    rw [List.getElem_map,List.getElem_zip,List.getElem_finRange,List.getElem_zipIdx]
    simp

theorem select (test : α → Bool) (xs : List α) (code : α → Fin xs.length)
    (h : (List.finRange xs.length).zip xs = xs.map (fun x => (code x,x))) :
    ((xs.filter test).map code).flatMap address = visit test xs 0 := by
  have g := enumerate xs
  rw [h,List.map_map] at g
  rw [visit,← g,List.flatMap_map,List.flatMap_map]
  have aux (ts : List α) :
      (ts.filter test).flatMap (fun x => address (code x)) =
      ts.flatMap (fun x => if test x then emit (code x).val else []) := by
    induction ts with
    | nil => rfl
    | cons x ts ih =>
      rw [List.filter_cons,List.flatMap_cons]
      split
      · rw [List.flatMap_cons,ih]; rfl
      · exact ih
  exact aux xs

namespace ClauseScan
open ATSClauses
variable {m n : Nat} (x : Instance m n) (s : State n) (a : Player m) (v : Action n a)

def members (i : Nat) :=
  match s with
  | none => visit (bit x a v) (states n) 0
  | some _ => emit i

theorem members_eq :
    ((list x s a v).map encode).flatMap address = members x s a v (encode s).val := by
  cases s with
  | none => exact select (bit x a v) _ encode (Emit.points_data n)
  | some j =>
    change address _ ++ [] = _
    rw [List.append_nil]
    rfl

def agent (i : Nat) :=
  (ATSClauses.actions n a).flatMap (fun v => members x s a v i ++ lastAction) ++ sep

def line (i : Nat) :=
  Flat.label (ATSClauses.label x s) ++ (sep ++ ((players m).flatMap (fun a => agent x s a i) ++ [false]))

theorem line_eq (j : ATSClauses.S n) :
    Flat.row (ATSClauses.row x j) = line x (decode j) j.val := by
  unfold Flat.row line
  have h := congrArg (fun l => l.flatMap (fun a => agent x (decode j) a j.val))
    (Emit.players_order m)
  have e : (ATSClauses.row x j).labels.toList = [ATSClauses.label x (decode j)] := rfl
  rw [e,List.flatMap_cons,List.flatMap_nil,List.append_nil,h,List.flatMap_map]
  simp only [ATSClauses.row,List.flatMap_map,Flat.player,agent]
  simp only [action,members_eq,encode_decode]

def produce :=
  false :: (states n).zipIdx.flatMap (fun q => line x q.1 q.2)

theorem exact_stream : tableInput (ATSClauses.row x) = produce x := by
  have e := enumerate (states n)
  change (Emit.points n).map _ = _ at e
  rw [Emit.points_order,List.map_map] at e
  rw [streaming,table,produce,← e,List.flatMap_map]
  simp only [line_eq]
  rfl

end ClauseScan

namespace SequentialScan
open ATSSNSAT
variable {m n p : Nat} (x : Instance m n p) (s : State n p) (a : Player m p) (v : Action n a)

theorem members_eq :
    ((list x s a v).map (directory x).points.encode).flatMap address =
      visit (allowed x s a v) (states n p) 0 :=
  select _ _ _ (Emit.points_data x)

def agent :=
  (ATSSNSAT.actions n a).flatMap (fun v => visit (allowed x s a v) (states n p) 0 ++ lastAction) ++ sep

def line :=
  [ATSSNSAT.label x s 0,ATSSNSAT.label x s 1].flatMap Flat.label ++
    (sep ++ ((players m p).flatMap (agent x s) ++ [false]))

theorem line_eq (j : Emit.Place n p) :
    Flat.row ((directory x).row j) = line x ((directory x).points.decode j) := by
  unfold Flat.row line
  have h := congrArg (fun l => l.flatMap (agent x ((directory x).points.decode j)))
    (Emit.agents_order x)
  rw [← Emit.labels_out,h,List.flatMap_map]
  have mov (i : Fin (players m p).length) :
        ((directory x).row j).moves i =
          (ATSSNSAT.actions n ((directory x).agents.decode i)).map (fun v =>
          (list x ((directory x).points.decode j) ((directory x).agents.decode i) v).map
          (directory x).points.encode) := rfl
  simp only [mov, Flat.player, List.flatMap_map,agent]
  simp only [action,members_eq]
  rfl

def produce := false :: (states n p).flatMap (line x)

theorem exact_stream : tableInput (directory x).row = produce x := by
  have h := congrArg (fun l => l.flatMap (line x)) (Emit.states_order x)
  rw [streaming,table,produce,h,List.flatMap_map]
  simp only [line_eq]

end SequentialScan
end ATL.Complexity.ATSPrintIndex.Flat
