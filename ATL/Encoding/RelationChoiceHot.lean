import ATL.Encoding.RelationChoiceOrder
import ATL.Complexity.IndexedRepeat

/-! A pin carries a single true tag bit after a false loss bit.
Use one live group index and fixed offsets within a group. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.Pins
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

def hot (r z : Nat) := List.replicate (z+1) false ++ [true] ++ List.replicate (r-z-1) false

theorem color_hot {α : Type} {r : Nat} (ids : Numbering α r) (x : α) :
    (Vector.ofFn (color ids (false,some x))).toList = hot r (ids.encode x).val := by
  rw [Vector.toList_ofFn,List.ofFn_succ,hot,List.replicate_succ]
  simp only [List.cons_append]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,List.length_replicate,List.length_cons,
      List.length_nil]
    omega
  · intro j h g
    rw [List.getElem_ofFn]
    change (some (ids.encode x) == some (⟨j,by simpa using h⟩ : Fin r)) = _
    by_cases small : j < (ids.encode x).val
    · rw [List.getElem_append_left (by simp; omega),List.getElem_append_left (by simp; omega),
        List.getElem_replicate]
      simp [Fin.ext_iff,Nat.ne_of_gt small]
    by_cases same : (ids.encode x).val = j
    · rw [List.getElem_append_left (by simp; omega),List.getElem_append_right (by simp; omega)]
      simp [Fin.ext_iff,same]
    rw [List.getElem_append_right (by simp; omega),List.getElem_replicate]
    simp [Fin.ext_iff,same]

structure Band where
  left : Quadratic
  groups : Quadratic
  right : Quadratic
  size : Nat
  inside : Nat

structure ValidBand (p : Band) (H j r z : Nat) : Prop where
  group : j < p.groups.eval H
  localBit : p.inside < p.size
  index : z = p.left.eval H + p.size * j + p.inside
  total : r = p.left.eval H + p.size * p.groups.eval H + p.right.eval H

def blanks (b : Nat) := List.replicate b false

theorem flat (b m : Nat) :
    (List.replicate m (blanks b)).flatten = blanks (b*m) := by
  induction m with
  | zero => simp [blanks]
  | succ m ih =>
    rw [List.replicate_succ,List.flatten_cons,ih,Nat.mul_succ,Nat.add_comm]
    exact List.replicate_append_replicate

def middle (p : Band) :=
  blanks (p.inside+1) ++ [true] ++ blanks (p.size-p.inside-1)

def code (k : Nat) (p : Band) :=
  HardAtomPrint.seq (QuadraticOutput.repeatCode k p.left [false]).farther
    (HardAtomPrint.seq (prior k (blanks p.size))
      (HardAtomPrint.seq (literal (middle p))
        (HardAtomPrint.seq (later k p.groups (blanks p.size))
          (QuadraticOutput.repeatCode k p.right [false]).farther)))

theorem run {j z : Nat} {p : Band} (cap : Root.Fits n a c k w)
    (bank : Bank c k w t j) (ok : ValidBand p D j (entryCount n a D) z) :
    Call I J (code k p) t t true (hot (entryCount n a D) z) := by
  obtain ⟨le,small,idx,total⟩ := ok
  have fit := cap.small.1
  have room := Nat.le_mul_of_pos_left (p.groups.eval D) (Nat.zero_lt_of_lt small)
  have home := bank.valid.neighbours 4 (by decide)
  have call := seq_run (farther home home (Root.repeated bank.ready p.left (by omega) false))
    (seq_run (prior_run bank (blanks p.size))
      (seq_run (literal_run I J t (middle p))
        (seq_run (later_run bank p.groups (blanks p.size) le (by omega))
          (farther home home (Root.repeated bank.ready p.right (by omega) false)))))
  rw [flat,flat] at call
  have sum : p.size * p.groups.eval D =
      p.size * j + p.size + p.size * (p.groups.eval D-j-1) := by
    rw [← Nat.mul_succ,← Nat.mul_add,show j+1+(p.groups.eval D-j-1) = p.groups.eval D by omega]
  have front : z+1 = p.left.eval D + (p.size*j + (p.inside+1)) := by omega
  have back : entryCount n a D-z-1 = p.size-p.inside-1 +
      (p.size*(p.groups.eval D-j-1) + p.right.eval D) := by omega
  rw [hot,front,back]
  simpa only [code,middle,blanks,← List.replicate_append_replicate,List.append_assoc] using call

end ATL.Encoding.Listed.Relation.ChoiceGraph.Pins
