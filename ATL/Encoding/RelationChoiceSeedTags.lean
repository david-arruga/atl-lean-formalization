import ATL.Encoding.RelationChoiceTerminalTags
import ATL.Complexity.SeedRows

/-! A time-zero claim ignores the proposed predecessor triple. The
address routine shares one input inspection across all proposed cells. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.SeedTags
open ATL.Complexity ClaimGame Vertex Rows
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open ClaimGame.Stream OutputLoop LiveTarget
variable {n a H k c : Nat} {w : Word} {t : Tape}
local notation "D" => deadline k w.length
local notation "I" => (0 : Position w)
local notation "J" => offset c 5 w
open StateCount IndexedRepeat HardAtomPrint Addressed
open StateRows RootSuccessors
open Questions NestedAddress

def loss (B : ClaimGame.Board n a H) (q : Fin (PairTraversal.count H))
    (x : Fin (cellCount n a)) :=
  decide (B.seed (ClaimRows.address q) ≠ (cells n a).decode x)

variable (M : Machine n a) (B : ClaimGame.Board n a H)

theorem target (q : Fin (PairTraversal.count H)) (zero : ClaimRows.time q = 0)
    (x : Fin (cellCount n a)) (v : Triple n a) :
    ClaimGame.step M B (StateRows.claim q x) v = Terminal.state n a H (loss B q x) := by
  unfold StateRows.claim
  rw [zero]
  simp [ClaimGame.step,Terminal.state,loss] <;> rfl

theorem address (q : Fin (PairTraversal.count H)) (zero : ClaimRows.time q = 0)
    (x : Fin (cellCount n a)) (v : Triple n a) (b : Bool) :
    (Pins.nextId M B (StateRows.claim q x) v b).val =
      (Pins.terminalAddress (loss B q x) b).eval n a H q.val := by
  erw [Pins.next_val,target M B q zero]
  cases loss B q x <;> simp [Terminal.state,Terminal.start,Pins.terminalAddress,Address.eval]
    <;> rfl

def ids (q : Fin (PairTraversal.count H)) (x : Fin (cellCount n a))
    (u : Fin (tripleCount n a)) :=
  let s := StateRows.claim q x
  let i := (ClaimGame.choices s).decode u
  [Pins.source s i false,Pins.source s i true,Questions.source s u]

def code (k : Nat) (x : Fin (cellCount n a)) (u : Fin (tripleCount n a)) (lost : Bool) :=
  let pinCode := fun b => Pins.writePin n a k (Pins.claimBand x u) (Pins.terminalAddress lost b)
  HardAtomPrint.seq (pinCode false) (HardAtomPrint.seq (pinCode true)
    (Questions.fixedMenu n a k (tripleCount n a) (claimPlan x) u.val))

theorem three_run (cap : Root.Fits n a c k w) (board : ClaimGame.Board n a D)
    (q : Fin (PairTraversal.count D)) (zero : ClaimRows.time q = 0)
    (bank : Bank c k w t q.val) (x : Fin (cellCount n a)) (u : Fin (tripleCount n a)) :
    Call I J (code (n := n) (a := a) k x u (loss board q x)) t t true
      ((ids q x u).flatMap (Rows.row (sideGraph M board false))) := by
  simp only [ids,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have pinCode := fun b => Pins.writePin_run M cap bank board b (Pins.claim_band q x u)
    (address M board q zero x _ b)
  exact seq_run (pinCode false) (seq_run (pinCode true)
    (Questions.fixed_run M cap bank board (claim_ok q x) u))

def group (k : Nat) (x : Fin (cellCount n a)) (lost : Bool) :=
  series (fun u => code (n := n) (a := a) k x u lost) (List.finRange (tripleCount n a))

theorem group_run (cap : Root.Fits n a c k w) (board : ClaimGame.Board n a D)
    (q : Fin (PairTraversal.count D)) (zero : ClaimRows.time q = 0)
    (bank : Bank c k w t q.val) (x : Fin (cellCount n a)) :
    Call I J (group (n := n) (a := a) k x (loss board q x)) t t true
      (((List.finRange (tripleCount n a)).flatMap (ids q x)).flatMap
        (Rows.row (sideGraph M board false))) := by
  rw [List.flatMap_assoc]
  exact series_run _ _ _ (three_run M cap board q zero bank x)

def cellsCode (k : Nat) (seed : Cell n a) :=
  series (fun x => group (n := n) (a := a) k x (decide (seed ≠ (cells n a).decode x)))
    (List.finRange (cellCount n a))

def indices (n a : Nat) (q : Fin (PairTraversal.count H)) :=
  (List.finRange (cellCount n a)).flatMap fun x =>
    (List.finRange (tripleCount n a)).flatMap (ids (n := n) (a := a) q x)

theorem cells_run (cap : Root.Fits n a c k w) (board : ClaimGame.Board n a D)
    (q : Fin (PairTraversal.count D)) (zero : ClaimRows.time q = 0)
    (bank : Bank c k w t q.val) :
    Call I J (cellsCode k (board.seed (ClaimRows.address q))) t t true
      ((indices n a q).flatMap (Rows.row (sideGraph M board false))) := by
  rw [indices,List.flatMap_assoc]
  exact series_run _ _ _ (group_run M cap board q zero bank)

def program (k : Nat) :=
  LiveProbe.inspect k (fun zero bit => cellsCode k (SeedRows.seed M zero bit))

theorem run (cap : Root.Fits n a c k w)
    (q : Fin (PairTraversal.count D)) (zero : ClaimRows.time q = 0)
    (bank : Bank c k w t q.val) :
    Call I J (program M k) t t true
      ((indices n a q).flatMap (Rows.row (sideGraph M (M.circle D w) false))) := by
  have eq : (ClaimRows.address q).val = q.val := by
    have e := PairTraversal.index_coords D q.val
    change Circular.width D * (ClaimRows.time q).val + (ClaimRows.address q).val = _ at e
    simpa only [zero,Fin.val_zero,Nat.mul_zero,Nat.zero_add] using e
  have r := cells_run M cap (M.circle D w) q zero bank
  rw [← SeedRows.seed_eq,eq] at r
  exact LiveProbe.inspect_run (fun z bit => cellsCode k (SeedRows.seed M z bit)) bank r

end ATL.Encoding.Listed.Relation.ChoiceGraph.SeedTags
