import ATL.Encoding.RelationChoiceCut
import ATL.Complexity.NestedWalk

/-! Indexed questions at arbitrary root addresses. The outer address
and the address being printed can differ even when the symbol and
control agree. -/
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
open NestedAddress
local notation "P" => offset c 6 w

theorem match_address (r i : Circular.Index H) (x s : Fin (3+a)) (y q : Fin n) :
    (moveId r x y == moveId i s q) =
      matchAt (decide (r.val = i.val)) (a := a) x s y q := by
  rw [Bool.eq_iff_iff,beq_iff_eq,Fin.ext_iff,move_number,move_number,matchAt,
    Bool.and_eq_true,decide_eq_true_iff,beq_iff_eq]
  have lt := Pins.inside_lt x y
  have gt := Pins.inside_lt s q
  constructor
  · intro h
    have e : r.val = i.val := by
      by_cases a1 : r.val < i.val
      · have le := Nat.mul_le_mul_left ((3+a)*n) a1
        rw [Nat.mul_succ] at le
        omega
      by_cases a2 : i.val < r.val
      · have le := Nat.mul_le_mul_left ((3+a)*n) a2
        rw [Nat.mul_succ] at le
        omega
      omega
    rw [e] at h
    exact ⟨e,Nat.add_left_cancel h⟩
  · rintro ⟨h,g⟩
    rw [h,g]

theorem dynamic_reply (r i : Circular.Index H) (x s : Fin (3+a)) (y q : Fin n) :
    (reply (root n a H) (moveId r x y) (moveId i s q)).val =
      (rootField (a := a) (decide (r.val = i.val)) x s y q).eval n a H i.val := by
  erw [reply_val,tagId,Root.tag_id,move_number,match_address]
  simp only [rootField,Address.eval,Root.scale,tagStart,if_true,Nat.zero_mul,Nat.mul_zero]
  grind

def replies (r : Circular.Index H) (x : Fin (3+a)) (y : Fin n) (i : Circular.Index H) :=
  (List.finRange (3+a)).flatMap fun s =>
    (List.finRange n).flatMap fun q =>
      dest (reply (root n a H) (moveId r x y) (moveId i s q))

theorem dynamic_emit (cap : Root.Fits n a c k w)
    (r : Circular.Index D) (x : Fin (3+a)) (y : Fin n) :
    NestedAddress.Emits c k w (groupCode (a := a) k x y) r.val (replies (a := a) r x y) := by
  intro i v bank
  unfold groupCode replies
  apply series_run
  intro s
  apply series_run
  intro q
  exact Addressed.field_run cap bank _ _ (dynamic_reply r i x s y q)

def askCode (k : Nat) (x : Fin (3+a)) (y : Fin n) :=
  HardAtomPrint.seq (Root.plain n a k false).farther.farther
    (NestedAddress.walk (groupCode (a := a) k x y) (RootLoop.test k))

theorem dynamic_run (M : Machine n a) (board : ClaimGame.Board n a D)
    (cap : Root.Fits n a c k w) (r : Circular.Index D) (h : Saved c k w t r.val 0)
    (x : Fin (3+a)) (y : Fin n) :
    Call I P (askCode (a := a) k x y) t t true
      (Rows.row (sideGraph M board false) (source (root n a D) (moveId r x y))) := by
  erw [row_eq,in_order n a D]
  have home := h.valid.neighbours 5 (by decide)
  have prev := h.bank.valid.neighbours 4 (by decide)
  have header := farther home home (farther prev prev (Root.plain_run cap h.bank.ready false))
  simp only [List.replicate_succ,Bool.false_eq_true,if_false,Nat.add_zero] at header
  exact seq_run header (walk_run (dynamic_emit cap r x y) (RootLoop.width_boundary cap.old) h)

variable (M : Machine n a) (B : ClaimGame.Board n a H)

def dynamicThree (k : Nat) (x : Fin (3+a)) (y : Fin n) :=
  let p := Pins.rootBand (a := a) x y
  let pinCode := fun b => (Pins.writePin n a k p (Pins.rootAddress M x y b)).farther
  HardAtomPrint.seq (pinCode false) (HardAtomPrint.seq (pinCode true) (askCode (a := a) k x y))

theorem dynamic_three (cap : Root.Fits n a c k w) (board : ClaimGame.Board n a D)
    (r : Circular.Index D) (h : Saved c k w t r.val 0) (x : Fin (3+a)) (y : Fin n) :
    Call I P (dynamicThree M k x y) t t true
      ((triple (n := n) (a := a) (H := D) (moveId r x y)).flatMap
        (Rows.row (sideGraph M board false))) := by
  simp only [triple,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have home := h.valid.neighbours 5 (by decide)
  have pinCode := fun b => farther home home (Pins.root_run M cap board r h.bank x y b)
  exact seq_run (pinCode false) (seq_run (pinCode true) (dynamic_run M board cap r h x y))

end ATL.Encoding.Listed.Relation.ChoiceGraph.Questions
