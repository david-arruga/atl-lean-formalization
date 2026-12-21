import ATL.Encoding.RelationChoiceBands

/-! A pin has one successor, the base on the same side of the
transition target. Both pin rows share the same one-hot label. -/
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
open StateRows RootSuccessors

def source (s : Node n a H) (i : Choice s) (b : Bool) :=
  (numberedVertices n a H).encode (pin s i b)

theorem source_val (s : Node n a H) (i : Choice s) (b : Bool) :
    (source s i b).val = tagStart n a H + (3*((tags n a H).encode ⟨s,i⟩).val + b.toNat) := by
  cases b <;> rfl

variable (M : Machine n a) (B : ClaimGame.Board n a H)

def nextId (s : Node n a H) (i : Choice s) (b : Bool) :=
  (numberedVertices n a H).encode (base (ClaimGame.step M B s i) b)

theorem next_val (s : Node n a H) (i : Choice s) (b : Bool) :
    (nextId M B s i b).val =
      3*((states n a H).encode (ClaimGame.step M B s i)).val + b.toNat := by
  cases b <;> rfl

def bits (s : Node n a H) (i : Choice s) (b : Bool) :=
  hot (entryCount n a H) ((tags n a H).encode ⟨s,i⟩).val ++ putHeader 1 [] ++
    dest (nextId M B s i b)

theorem pin_row (s : Node n a H) (i : Choice s) (b : Bool) :
    row (sideGraph M B false) (source s i b) = bits M B s i b := by
  simp only [source,Rows.row,sideGraph,graph,Numbering.decode_encode]
  change (Vector.ofFn (color (tags n a H) (false,some ⟨s,i⟩))).toList ++
    (putHeader 1 [] ++ (dest (nextId M B s i b) ++ [])) = _
  rw [color_hot,List.append_nil,bits,List.append_assoc]

def writePin (n a k : Nat) (p : Band) (d : Address) :=
  HardAtomPrint.seq (HardAtomPrint.seq (code k p) (literal (putHeader 1 [])))
    (fieldCode n a k d)

theorem writePin_run {j : Nat} {s : Node n a D} {i : Choice s} {p : Band} {d : Address}
    (cap : Root.Fits n a c k w) (bank : Bank c k w t j)
    (board : ClaimGame.Board n a D) (b : Bool)
    (ok : ValidBand p D j (entryCount n a D) ((tags n a D).encode ⟨s,i⟩).val)
    (addr : (nextId M board s i b).val = d.eval n a D j) :
    Call I J (writePin n a k p d) t t true (row (sideGraph M board false) (source s i b)) := by
  rw [pin_row]
  exact seq_run (seq_run (run cap bank ok) (literal_run I J t _))
    (Addressed.field_run cap bank d _ addr)

def rootAddress (s : Fin (3+a)) (q : Fin n) (b : Bool) : Address :=
  if M.answer q = some true then
    ⟨false,0,3*cellCount n a,3*cellCount n a,3*(3+((1+n)*s.val+(1+q.val)))+b.toNat⟩
  else ⟨false,0,0,0,6+b.toNat⟩

def rootChoice (i : Circular.Index H) (s : Fin (3+a)) (q : Fin n) :=
  (ClaimGame.choices (.root : Node n a H)).decode (moveId i s q)

theorem root_addr (i : Circular.Index H) (s : Fin (3+a)) (q : Fin n) (b : Bool) :
    (nextId M B .root (rootChoice i s q) b).val = (rootAddress M s q b).eval n a H i.val := by
  rw [next_val]
  have h : (states n a H).encode (ClaimGame.step M B .root (rootChoice i s q)) =
      destination M i s q := RootSuccessors.target_eq M B i s q
  rw [h,destination_number,rootAddress]
  split <;> simp only [Address.eval,Bool.false_eq_true,if_false] <;> grind

theorem root_run (cap : Root.Fits n a c k w) (board : ClaimGame.Board n a D)
    (i : Circular.Index D) (bank : Bank c k w t i.val)
    (s : Fin (3+a)) (q : Fin n) (b : Bool) :
    Call I J (writePin n a k (rootBand (a := a) s q) (rootAddress M s q b)) t t true
      (row (sideGraph M board false) (source .root (rootChoice i s q) b)) :=
  writePin_run M cap bank board b (root_band i s q) (root_addr M board i s q b)

def terminalAddress (loss b : Bool) : Address :=
  ⟨false,0,0,0,Terminal.start loss + b.toNat⟩

theorem terminal_run (cap : Root.Fits n a c k w) (board : ClaimGame.Board n a D)
    (bank : Bank c k w t 0) (loss b : Bool) :
    Call I J (writePin n a k (terminalBand n a loss) (terminalAddress loss b)) t t true
      (row (sideGraph M board false)
        (source (Terminal.state n a D loss) (Terminal.sole n a D loss) b)) := by
  apply writePin_run M cap bank board b (terminal_band n a D loss)
  rw [next_val]
  cases loss <;> simp [Terminal.state,Terminal.start,ClaimGame.step,terminalAddress,Address.eval]
    <;> rfl

end ATL.Encoding.Listed.Relation.ChoiceGraph.Pins
