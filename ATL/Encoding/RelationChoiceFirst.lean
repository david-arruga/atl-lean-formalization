import ATL.Encoding.RelationChoiceQuestions

/-! Indexed questions for the first root address. While the reply
loop visits each address, a zero test recognizes the selected group. -/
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

def root (n a H : Nat) : Node n a H := .root

def atZero (s : Fin (3+a)) (q : Fin n) :=
  moveId (⟨0,PairTraversal.width_pos H⟩ : Circular.Index H) s q

theorem zero_run {j : Nat} (bank : Bank c k w t j) :
    Call I J (RegisterAccess.call false 1) t t (decide (j = 0)) [] := by
  obtain ⟨ds,len,stored,val⟩ := bank.address
  have check := slot_call (i := I) false bank.valid (by decide : 4 < 5) (by decide)
    len stored (Nat.le_refl _)
  have eq : layout G ds t = t := stored
  have e : BinaryCounter.flag false ds = decide (j = 0) := by
    rw [Bool.eq_iff_iff,zero_iff,val,decide_eq_true_iff]
  unfold updated at check
  rw [test_digits,eq,e] at check
  exact quiet check

def matchAt (z : Bool) (x s : Fin (3+a)) (y q : Fin n) :=
  z && (n*x.val+y.val == n*s.val+q.val)

theorem matchesAt (i : Circular.Index H) (x s : Fin (3+a)) (y q : Fin n) :
    (atZero (H := H) x y == moveId i s q) =
      matchAt (decide (i.val = 0)) (a := a) x s y q := by
  rw [Bool.eq_iff_iff,beq_iff_eq,Fin.ext_iff,atZero,move_number,move_number,matchAt,
    Bool.and_eq_true,decide_eq_true_iff,beq_iff_eq]
  simp only [Nat.mul_zero,Nat.zero_add]
  by_cases h : i.val = 0
  · simp [h]
  have lt := Pins.inside_lt x y
  have le := Nat.le_mul_of_pos_right ((3+a)*n) (Nat.pos_of_ne_zero h)
  omega

def rootField (z : Bool) (x s : Fin (3+a)) (y q : Fin n) : Address :=
  ⟨true,0,0,Root.scale n a,3*(n*s.val+q.val)+(matchAt (a := a) z x s y q).toNat⟩

theorem root_reply (i : Circular.Index H) (x s : Fin (3+a)) (y q : Fin n) :
    (reply (root n a H) (atZero x y) (moveId i s q)).val =
      (rootField (a := a) (decide (i.val = 0)) x s y q).eval n a H i.val := by
  erw [reply_val,tagId]
  erw [Root.tag_id,move_number,matchesAt]
  simp only [rootField,Address.eval,Root.scale,tagStart,if_true,Nat.zero_mul,Nat.mul_zero]
  grind

def groupCode (k : Nat) (x : Fin (3+a)) (y : Fin n) (z : Bool) :=
  series (fun s => series (fun q => fieldCode n a k (rootField (a := a) z x s y q))
    (List.finRange n)) (List.finRange (3+a))

def answers (x : Fin (3+a)) (y : Fin n) (i : Circular.Index H) :=
  (List.finRange (3+a)).flatMap fun s =>
    (List.finRange n).flatMap fun q =>
      dest (reply (root n a H) (atZero x y) (moveId i s q))

def dispatch (k : Nat) (x : Fin (3+a)) (y : Fin n) :=
  Control.branch (RegisterAccess.call false 1) (groupCode (a := a) k x y)

theorem dispatch_run (cap : Root.Fits n a c k w) (x : Fin (3+a)) (y : Fin n) :
    RootLoop.Emits c k w (dispatch (a := a) k x y) (answers (H := D) (a := a) x y) := by
  intro i v bank
  have h : Call I J (groupCode (a := a) k x y (decide (i.val = 0))) v v true
      (answers (a := a) x y i) := by
    unfold groupCode answers
    apply series_run
    intro s
    apply series_run
    intro q
    exact Addressed.field_run cap bank _ _ (root_reply i x s y q)
  exact branch (groupCode (a := a) k x y) (zero_run bank) h

def askFirst (k : Nat) (x : Fin (3+a)) (y : Fin n) :=
  HardAtomPrint.seq (Root.plain n a k false).farther
    (RootLoop.walk (dispatch (a := a) k x y) (RootLoop.test k))

theorem in_order (n a H : Nat) (f : Fin (rootCount n a H) → Word) :
    (List.finRange (rootCount n a H)).flatMap f =
      (List.finRange (Circular.width H)).flatMap fun i =>
        (List.finRange (3+a)).flatMap fun s =>
          (List.finRange n).flatMap fun q => f (moveId i s q) := by
  rw [← ordered,movesInOrder]
  simp only [List.flatMap_assoc,List.flatMap_map]

theorem ask_run (M : Machine n a) (board : ClaimGame.Board n a D)
    (cap : Root.Fits n a c k w) (bank : Bank c k w t 0) (x : Fin (3+a)) (y : Fin n) :
    Call I J (askFirst (a := a) k x y) t t true
      (Rows.row (sideGraph M board false) (source (root n a D) (atZero x y))) := by
  erw [row_eq]
  have home := bank.valid.neighbours 4 (by decide)
  have h := farther home home (Root.plain_run cap bank.ready false)
  simp only [List.replicate_succ,Bool.false_eq_true,if_false,Nat.add_zero] at h
  erw [in_order n a D]
  exact seq_run h (RootLoop.run_with (dispatch_run cap x y) (RootLoop.width_boundary cap.old) bank)

end ATL.Encoding.Listed.Relation.ChoiceGraph.Questions
