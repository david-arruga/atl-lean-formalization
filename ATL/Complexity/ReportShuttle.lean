import ATL.Complexity.ReportSource

/-! Move the last remaining source bit into the rightmost free slot.
The return cursor belongs to the scratch component. Source and target
addresses may overlap without any aliasing of their values. -/
namespace ATL.Complexity.ReportShuttle
open Encoding DecisionLink TickPath TrackProduct QueryTransport PinEntry RegionPass
  ReportSource WordStage

abbrev State := Fin 14
def carry (b : Bool) : State := if b then 6 else 5
def skip (b : Bool) : State := if b then 8 else 7
def fill (b : Bool) : State := if b then 10 else 9

def src (z : WordStage.Cell) := (RowTrack.read (read 45 total z).1).2
def put (z : WordStage.Cell) (b : Bool) : WordStage.Cell :=
  let p := read 864 3 (inner z).1
  let a := (FieldCell.read p.1).1
  pack (read 45 total z).1 (pack (pack (FieldCell.pack a (.input b)) p.2) (inner z).2)

def machine : Machine 14 alphabet where
  start := 0
  answer p := if p == 13 then some true else none
  transition p z :=
    if p == 0 then ⟨1,set z (.input true),.left⟩
    else if p == 1 then ⟨if src z == .blank then 2 else 1,z,.left⟩
    else if p == 2 then
      if src z == .blank then ⟨3,z,.right⟩ else ⟨2,z,.left⟩
    else if p == 3 then
      if src z == RegionTape.sep then ⟨4,z,.left⟩ else ⟨3,z,.right⟩
    else if p == 4 then
      if src z == .blank then ⟨12,z,.right⟩
      else ⟨carry (src z == .input true),set z (.input false),.right⟩
    else if p == 5 || p == 6 then
      ⟨if src z == .blank then skip (p == 6) else p,z,.right⟩
    else if p == 7 || p == 8 then ⟨fill (p == 8),z,.right⟩
    else if p == 9 || p == 10 then
      if seen z == .blank then ⟨11,put z (p == 10),.left⟩ else ⟨p,z,.left⟩
    else if p == 11 then
      if (inner z).2 == .input false then ⟨4,set z .blank,.left⟩ else ⟨11,z,.left⟩
    else if (inner z).2 == .input true then ⟨13,set z .blank,.stay⟩ else ⟨12,z,.right⟩

variable (x : GameInput) (s : Fin x.states.val) (i : Nat)
  (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val

def aux (j : Int) := (FieldCell.read (DistanceStream.input x s r j)).1
def payload (n : Nat) (j : Int) : Symbol 21 :=
  if dst Q n ≤ j ∧ j < 0 then HitField.source (encodeGame x) r j else .blank

def marks (k : Option Int) : Tape 72 := fun j =>
  if k = some j then .input false else if j = i then .input true else .blank

def state (n : Nat) (p : Tape 72) :=
  board (IndexedAtom.layoutAt x (r :: st)) (tape (FieldCell.tape (aux x s r)
    (payload x r n)) (QueryCleanup.emptyMarks x s)) p

local notation "T" => state x s r st

theorem source (n : Nat) (p : Tape 72) (j : Int) :
    src (T n p j) = RegionTape.layout x (r :: st) j := by
  simp only [src,state,board,tape,unpack,IndexedAtom.layoutAt,RowTrack.tape,RowTrack.unpack]

theorem flag (n : Nat) (p : Tape 72) (j : Int) :
    (inner (T n p j)).2 = p j := by
  simp only [inner,state,board,tape,unpack]

theorem mark (n : Nat) (p : Tape 72) (j : Int) (y : Symbol 72) :
    set (T n p j) y = T n (fun _ => y) j := by
  simp only [WordStage.set,inner,state,board,tape,unpack]

theorem value (n : Nat) (p : Tape 72) (j : Int) :
    seen (T n p j) = payload x r n j := by
  simp only [seen,inner,state,board,tape,unpack,FieldCell.tape,FieldCell.unpack]

theorem target (n : Nat) (l : n < Q) :
    payload x r n (dst Q n) = .input (atS r ⟨n,l⟩) := by
  simp [payload,dst,HitField.source,HitField.top,show -(Q : Int)+n < 0 by omega,
    show (-(Q : Int)+n+(Q : Int)).toNat = n by omega,l,show -(Q : Int) ≤ -(Q : Int)+n by omega]

theorem finished : T 0 blank = StagedPredecessor.input x s r (r :: st) := by
  have e : payload x r 0 = fun j => if j < 0 then HitField.source (encodeGame x) r j else .blank := by
    funext j
    by_cases h : j < -(Q : Int)
    · simp [payload,dst,HitField.source,HitField.top,show ¬ -(Q : Int) ≤ j by omega,
        show j < 0 by omega]
    simp [payload,dst,show -(Q : Int) ≤ j by omega]
  have g : ∀ j, (FieldCell.read (DistanceStream.input x s r j)).2 = HitField.source (encodeGame x) r j := by
    intro j; rw [DistanceStream.input,DistanceTape.view,FieldCell.tape,FieldCell.unpack]
  unfold StagedPredecessor.input WordStage.stage WordStage.layer
  simp only [g,state,e]; rfl

end ATL.Complexity.ReportShuttle
