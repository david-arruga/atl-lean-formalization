import ATL.Complexity.StackReport

/-! Marker construction runs on the same product alphabet as the query.
The persistent index provides word bits, row marks and opcode marks. -/
namespace ATL.Complexity.BoundaryBoard
open Encoding DecisionLink TickPath TrackProduct TransportMotion RegionPass
  PinEntry QueryTransport QueryView

abbrev Cell := Symbol alphabet
abbrev Layer := FieldCell.Layer
def zero : FieldCell.Aux := ⟨.plain,none,none⟩
def empty : Layer := fun _ => zero
def ink (z : Cell) := (FieldCell.read (read 864 3 (WordStage.inner z).1).1).1
def sign (z : Cell) := (read 864 3 (WordStage.inner z).1).2
def row (z : Cell) := (RowTrack.read (read 45 total z).1).1
def endpoint (z : Cell) := row z || MaskBoundary.edge (read 45 total z).1
def scratch (z : Cell) := (WordStage.inner z).2
def paint (z : Cell) (a : FieldCell.Aux) (b : Symbol 3) (p : Symbol 72) : Cell :=
  pack (read 45 total z).1 (pack (pack (FieldCell.pack a .blank) b) p)
def change {a : Nat} (s : Tape a) (j : Int) (y : Symbol a) : Tape a :=
  fun k => if k = j then y else s k
def ret (i : Nat) := change QueryTransport.blank i (.input true)
def patch (l : Layer) (j : Int) (f : FieldCell.Aux → FieldCell.Aux) : Layer :=
  fun k => if k = j then f (l k) else l k

variable (x : GameInput) (st : List (Report x.states.val)) (a : Layer) (m : Tape 3) (p : Tape 72)
def work := board (IndexedAtom.layoutAt x st) (tape (FieldCell.tape a (fun _ => .blank)) m) p

local notation "V" => work x st a m p
theorem projections (j : Int) :
    ink (V j) = a j ∧ sign (V j) = m j ∧ scratch (V j) = p j ∧
    row (V j) = RowOffsets.marks x j ∧
    ReportShuttle.src (V j) = RegionTape.layout x st j := by
  simp only [ink,sign,scratch,row,ReportShuttle.src,WordStage.inner,work,board,tape,
    unpack,FieldCell.tape,FieldCell.unpack,IndexedAtom.layoutAt,RowTrack.tape,RowTrack.unpack]
  simp

theorem data (j : Nat) : WordStage.original (V j) = Machine.initialTape (encodeGame x) j := by
  simp only [WordStage.original,work,board,tape,unpack,IndexedAtom.layoutAt,RowTrack.tape,
    RowTrack.unpack,RegionTape.layout,RegionTape.keep _ _ _ (by omega : -3 ≤ (j : Int)),
    ProgramMarks.unchanged]

theorem cursor : InputCursor.At (fun j => WordStage.original (V j)) 0 (encodeGame x) := by
  intro j l
  have g := InputCursor.start 9 (encodeGame x) j l
  rw [Int.zero_add] at g
  simp only [Int.zero_add,data,g]

theorem edge (j : Nat) :
    endpoint (V j) = true ↔ RowOffsets.marks x j = true ∨
      j ∈ ProgramIndex.startsAt x ∨ (encodeGame x).length ≤ j := by
  rw [endpoint,Bool.or_eq_true,(projections x st a m p j).2.2.2.1]
  simp only [work,board,tape,unpack,MaskBoundary.detected]

theorem writeAt {n : Nat} {M : Machine n alphabet} {b c : Fin n} {move : Motion}
    (j : Int) (a' : Layer) (m' : Tape 3) (p' : Tape 72)
    (live : M.answer b = none)
    (cmd : M.transition b (V j) = ⟨c,paint (V j) (a' j) (m' j) (p' j),move⟩)
    (same : ∀ k, k ≠ j → a' k = a k ∧ m' k = m k ∧ p' k = p k) :
    Path M ⟨b,j,V⟩ 1 ⟨c,j+move.offset,work x st a' m' p'⟩ := by
  apply write live
  · rw [cmd]; simp only [paint,work,board,tape,unpack,FieldCell.tape]
  · intro k ne
    obtain ⟨e,g,h⟩ := same k ne
    simp only [work,board,tape,FieldCell.tape,e,g,h]

end ATL.Complexity.BoundaryBoard
