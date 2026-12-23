import ATL.Complexity.PremiseWriter
import ATL.Encoding.RelationChoiceChallengeTags

/-! The one-hot label refers to the current pair. Only the destination
field visits a neighbouring pair, and every visit restores the whole tape. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.ChallengeTags
open ATL.Complexity ClaimGame Vertex Rows
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open ClaimGame.Stream OutputLoop LiveTarget
variable {n a H k c : Nat} {w : Word} {t : Tape}
local notation "D" => deadline k w.length
local notation "I" => (0 : Position w)
local notation "J" => offset c 5 w
open StateCount IndexedRepeat HardAtomPrint Addressed StateRows

open PairRotate

def baseId (h : Fin H) (i : Circular.Index H) (y : Cell n a) (b : Bool) :=
  (numberedVertices n a H).encode (base (.claim h.castSucc i y) b)

def destination (y : Cell n a) (b : Bool) : Address :=
  ⟨false,0,0,3*cellCount n a,3*(3+((cells n a).encode y).val)+b.toNat⟩

theorem destination_eq (h : Fin H) (i : Circular.Index H) (y : Cell n a) (b : Bool) :
    (baseId h i y b).val = (destination y b).eval n a H (PairRotate.pair h i) := by
  have e : (baseId h i y b).val = 3*(PremiseWriter.dest h i y).val + b.toNat := by
    cases b <;> rfl
  rw [e,PremiseWriter.number]
  simp only [destination,Address.eval,Bool.false_eq_true,if_false,Nat.mul_zero,Nat.zero_mul,
    Nat.add_zero,Nat.zero_add]
  rw [Nat.mul_add 3 (cellCount n a * _),Nat.mul_assoc 3 (cellCount n a),Nat.add_assoc]

def field (k : Nat) (y : Cell n a) (b : Bool) := fieldCode n a k (destination y b)

theorem field_run (cap : Root.Fits n a c k w) (h : Fin D) (i : Circular.Index D)
    (bank : Bank c k w t (PairRotate.pair h i)) (y : Cell n a) (b : Bool) :
    Call I J (field k y b) t t true (Rows.dest (baseId h i y b)) :=
  Addressed.field_run cap bank _ _ (destination_eq h i y b)

def visit (k : Nat) (v : Triple n a) (b : Bool) : Branch → Routine
  | .left => PremiseWriter.visitAt (left k) (field k v.1 b) (right k)
  | .center => field k v.2.1 b
  | .right => PremiseWriter.visitAt (right k) (field k v.2.2 b) (left k)

variable (M : Machine n a)

theorem visit_run (cap : Root.Fits n a c k w) (h : Fin D) (i : Circular.Index D)
    (bank : Bank c k w t (PairRotate.pair h i)) (v : Triple n a) (b : Bool) (u : Branch) :
    Call I J (visit k v b u) t t true
      (Rows.dest (Pins.nextId M (M.circle D w) (.challenge h i v) u b)) := by
  cases u with
  | left =>
    exact PremiseWriter.visit_run (emit := field k v.1 b) (back := right k)
      (xs := Rows.dest (baseId h (Circular.left i) v.1 b)) bank (left_run h i bank cap.old)
      (fun s => field_run cap h _ s _ b)
      (fun s => by simpa only [Circular.right_left] using right_run h (Circular.left i) s cap.old)
  | center => exact field_run cap h i bank v.2.1 b
  | right =>
    exact PremiseWriter.visit_run (emit := field k v.2.2 b) (back := left k)
      (xs := Rows.dest (baseId h (Circular.right i) v.2.2 b)) bank (right_run h i bank cap.old)
      (fun s => field_run cap h _ s _ b)
      (fun s => by simpa only [Circular.left_right] using left_run h (Circular.right i) s cap.old)

def pinCode (k : Nat) (x : Fin (tripleCount n a)) (u : Fin 3) (b : Bool) :=
  HardAtomPrint.seq (HardAtomPrint.seq (Pins.code k (Pins.challengeBand (n := n) (a := a) x u))
    (literal (putHeader 1 []))) (visit k ((ClaimGame.triples n a).decode x) b (branches.decode u))

theorem pin_run (cap : Root.Fits n a c k w)
    (j : Fin (ChallengeRows.count D)) (bank : Bank c k w t j.val)
    (x : Fin (tripleCount n a)) (u : Fin 3) (b : Bool) :
    Call I J (pinCode (n := n) (a := a) k x u b) t t true
      (Rows.row (sideGraph M (M.circle D w) false)
        (Pins.source (StateRows.challenge j x) (branches.decode u) b)) := by
  have eq : PairRotate.pair (ChallengeRows.time j) (ChallengeRows.address j) = j.val :=
    Nat.div_add_mod _ _
  have hot := Pins.run cap bank (Pins.challenge_band (n := n) (a := a) j x u)
  rw [← eq] at bank
  erw [Pins.pin_row]
  exact seq_run (seq_run hot (literal_run I J t _))
    (visit_run M cap _ _ bank ((ClaimGame.triples n a).decode x) b (branches.decode u))

end ATL.Encoding.Listed.Relation.ChoiceGraph.ChallengeTags
