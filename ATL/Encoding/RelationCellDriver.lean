import ATL.Encoding.RelationCell

/-! Route the old-cell read and both clauses on the same pair of streams. -/
namespace ATL.Encoding.Listed.Relation.VM.Cell
open Forward Physical RelationCheck
open Gather (push push_append)

abbrev System (s : Script.Cmd) := Local.System (Script.PC (Script.code s))
def device (s : Script.Cmd) := Driver.localTape (Script.program s)

def launch (s : Script.Cmd) (l h w o : Tape) : System s :=
  ⟨.fetch (Script.pc (Script.code s) 0),{Rows.blank with left := l,right := h,width := w,out := o}⟩

inductive State (back : Bool) where
  | old (l h : Tape) (s : System Framed.write)
  | check (i j : Tape) (s : System (write back))

variable {back : Bool}

def tick : State back → State back
  | .old l h s =>
    if (device Framed.write).stopped s then
      .check s.tapes.left s.tapes.right (launch (write back) l h s.tapes.width s.tapes.out)
    else .old l h ((device Framed.write).tick s)
  | .check i j s => .check i j ((device (write back)).tick s)

def stopped : State back → Bool
  | .old .. => false
  | .check _ _ s => (device (write back)).stopped s

def machine (back : Bool) : Driver (State back) := ⟨tick,stopped⟩

theorem link (l h : Tape) (s : System Framed.write) (e : (device Framed.write).stopped s = false) :
    (machine back).tick (.old l h s) = .old l h ((device Framed.write).tick s) := by
  simp only [machine,tick,e,Bool.false_eq_true,if_false]

variable {q r p : Nat} (back : Bool) (X : Table q p) (Y : Table r p) (i : Key q r)

def readTime := Framed.time r i.1.val i.2.val

def ticks := 2*(readTime i+1)+1+2*(time (X.menu i.1) (Y.menu i.2) back+1)

def idx (n : Nat) := place (putHeader n [])

def start (l h o : Word) : State back :=
  .old (place (Rows.record (X.menu i.1) ++ l)) (place (Rows.record (Y.menu i.2) ++ h))
    (launch Framed.write (idx i.1.val) (idx i.2.val) (place (AddressWriter.ones r)) (place o))

def finish (l h o : Word) : State back :=
  .check (idx i.1.val) (idx i.2.val)
    (Local.install (Script.exitAt (write back) (Nest.frame (X.menu i.1) (Y.menu i.2) r l h o)))

theorem first (l h o : Word) :
    (machine back).First (start back X Y i l h o) (ticks back X Y i)
      (finish back X Y i l h (push (instruction back X Y i) o)) := by
  have g := Script.physical (Framed.read {} [] [] r i.1.val i.2.val o)
  have a : Framed.bits r i.1.val i.2.val = (Expr.read i).bits addr := by
    rw [Expr.bits,rowMajor]; rfl
  rw [a] at g
  have h' := Script.physical (run (X.menu i.1) (Y.menu i.2) back l h (push ((Expr.read i).bits addr) o))
  have b := Initial.transport h' (machine back) (State.check (idx i.1.val) (idx i.2.val))
    (fun _ _ => rfl) (fun _ => rfl)
  rw [eq,push_append]
  exact g.thenRun (machine back) (State.old (place (Rows.record (X.menu i.1) ++ l))
    (place (Rows.record (Y.menu i.2) ++ h))) (link _ _) (fun _ => rfl) b

def clock (N : Nat) := 2*(Nest.readCost N+1)+1+2*(budget N+1)

theorem upper (N : Nat) (hq : q ≤ N) (hr : r ≤ N)
    (a : Fits (X.menu i.1) N) (b : Fits (Y.menu i.2) N) : ticks back X Y i ≤ clock N := by
  have e : readTime i ≤ Nest.readCost N := Nest.read_le false hr
    (Nat.le_trans (Nat.le_of_lt i.1.isLt) hq) (Nat.le_trans (Nat.le_of_lt i.2.isLt) hr)
  have g := bound _ _ back N hq hr a b
  unfold ticks clock
  omega

end ATL.Encoding.Listed.Relation.VM.Cell
