import ATL.Encoding.RelationCursor

/-! Generate a full row-major stage. Each cursor transfers its index
and remaining rows to the cell writer while keeping only its log. -/
namespace ATL.Encoding.Listed.Relation.VM.Sweep
open Forward Physical
open Cursor (Pos)

def fence := Script.Cmd.seq (Script.emitBit true)
  (.seq (Script.emitBit true) (.seq (Script.emitBit true) (Script.emitBit true)))

inductive State (back : Bool) where
  | row (x y : Pos) (w o : Tape)
  | col (x y : Pos) (w o : Tape)
  | write (a b : Tape) (s : Cell.State back)
  | right (x : Pos) (w o : Tape) (s : Cell.System Cursor.move)
  | resetY (x : Pos) (w o : Tape) (s : Cell.System Cursor.rewind)
  | left (y : Pos) (w o : Tape) (s : Cell.System Cursor.move)
  | resetX (y : Pos) (w o : Tape) (s : Cell.System Cursor.rewind)
  | close (x y : Pos) (w : Tape) (s : Cell.System fence)

variable {back : Bool}

def forward (a b : Tape) : Cell.State back → State back
  | .check i j s =>
    .right ⟨s.tapes.left,a,i⟩ s.tapes.width s.tapes.out
      (Cursor.launch Cursor.move ⟨s.tapes.right,b,j⟩)
  | .old l h s => .write a b (.old l h s)

def tick : State back → State back
  | .row x y w o =>
    if (Physical.scan x.rows).isSome then .col x y w o
    else .resetX y w o (Cursor.launch Cursor.rewind x)
  | .col x y w o =>
    if (Physical.scan y.rows).isSome then
      .write x.log y.log (.old x.rows y.rows (Cell.launch Framed.write x.index y.index w o))
    else .resetY x w o (Cursor.launch Cursor.rewind y)
  | .write a b s =>
    if Cell.stopped s then forward a b s else .write a b (Cell.tick s)
  | .right x w o s =>
    if (Cell.device Cursor.move).stopped s then .col x (Cursor.project s) w o
    else .right x w o ((Cell.device Cursor.move).tick s)
  | .resetY x w o s =>
    if (Cell.device Cursor.rewind).stopped s then
      .left (Cursor.project s) w o (Cursor.launch Cursor.move x)
    else .resetY x w o ((Cell.device Cursor.rewind).tick s)
  | .left y w o s =>
    if (Cell.device Cursor.move).stopped s then .row (Cursor.project s) y w o
    else .left y w o ((Cell.device Cursor.move).tick s)
  | .resetX y w o s =>
    if (Cell.device Cursor.rewind).stopped s then
      .close (Cursor.project s) y w (Cell.launch fence (place []) (place []) (place []) o)
    else .resetX y w o ((Cell.device Cursor.rewind).tick s)
  | .close x y w s => .close x y w ((Cell.device fence).tick s)

def stopped : State back → Bool
  | .close _ _ _ s => (Cell.device fence).stopped s
  | _ => false

def machine (back : Bool) : Driver (State back) := ⟨tick,stopped⟩

theorem next {x y : State back} {n : Nat} (h : stopped x = false)
    (g : (machine back).First (tick x) n y) : (machine back).First x (n+1) y := by
  refine ⟨g.eq,g.stop,?_⟩
  intro i hi
  cases i with
  | zero => exact h
  | succ i => exact g.live i (Nat.lt_of_succ_lt_succ hi)

theorem writeLink (a b : Tape) (s : Cell.State back) (h : (Cell.machine back).stopped s = false) :
    (machine back).tick (.write a b s) = .write a b ((Cell.machine back).tick s) := by
  change Cell.stopped s = false at h
  simp only [machine,tick,h,Bool.false_eq_true,if_false]
  rfl

theorem rightLink (x : Pos) (w o : Tape) (s : Cell.System Cursor.move)
    (h : (Cell.device Cursor.move).stopped s = false) :
    (machine back).tick (.right x w o s) =
      .right x w o ((Cell.device Cursor.move).tick s) := by
  simp only [machine,tick,h,Bool.false_eq_true,if_false]

theorem resetYLink (x : Pos) (w o : Tape) (s : Cell.System Cursor.rewind)
    (h : (Cell.device Cursor.rewind).stopped s = false) :
    (machine back).tick (.resetY x w o s) =
      .resetY x w o ((Cell.device Cursor.rewind).tick s) := by
  simp only [machine,tick,h,Bool.false_eq_true,if_false]

theorem leftLink (x : Pos) (w o : Tape) (s : Cell.System Cursor.move)
    (h : (Cell.device Cursor.move).stopped s = false) :
    (machine back).tick (.left x w o s) =
      .left x w o ((Cell.device Cursor.move).tick s) := by
  simp only [machine,tick,h,Bool.false_eq_true,if_false]

theorem resetXLink (x : Pos) (w o : Tape) (s : Cell.System Cursor.rewind)
    (h : (Cell.device Cursor.rewind).stopped s = false) :
    (machine back).tick (.resetX x w o s) =
      .resetX x w o ((Cell.device Cursor.rewind).tick s) := by
  simp only [machine,tick,h,Bool.false_eq_true,if_false]

end ATL.Encoding.Listed.Relation.VM.Sweep
