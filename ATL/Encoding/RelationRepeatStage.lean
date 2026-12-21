import ATL.Encoding.RelationRepeatCount

namespace ATL.Encoding.Listed.Relation.VM.Stages
open Forward Physical RelationCheck
open Gather (push push_append)

inductive State (back : Bool) where
  | more (i j n x y w o : Tape)
  | stage (i j n : Tape) (s : Sweep.State back)
  | point (s : Cell.System Framed.write)

variable {back : Bool}

def forward (i j n : Tape) : Sweep.State back → State back
  | .close x y w s => .more i j n x.rows y.rows w s.tapes.out
  | s => .stage i j n s

def table (x : Tape) : Cursor.Pos := ⟨x,place [],Cell.idx 0⟩

def tick : State back → State back
  | .more i j n x y w o =>
    if (Physical.scan n).isSome then
      .stage i j (Physical.move n ⟨none,.left⟩) (.row (table x) (table y) w o)
    else .point (Cell.launch Framed.write i j w o)
  | .stage i j n s =>
    if Sweep.stopped s then forward i j n s else .stage i j n (Sweep.tick s)
  | .point s => .point ((Cell.device Framed.write).tick s)

def stopped : State back → Bool
  | .point s => (Cell.device Framed.write).stopped s
  | _ => false

def machine (back : Bool) : Driver (State back) := ⟨tick,stopped⟩

theorem link (i j n : Tape) (s : Sweep.State back) (h : (Sweep.machine back).stopped s = false) :
    (machine back).tick (.stage i j n s) = .stage i j n ((Sweep.machine back).tick s) := by
  change Sweep.stopped s = false at h
  simp only [machine,tick,h,Bool.false_eq_true,if_false]
  rfl

theorem next {x y : State back} {n : Nat} (h : stopped x = false)
    (g : (machine back).First (tick x) n y) : (machine back).First x (n+1) y := by
  refine ⟨g.eq,g.stop,?_⟩
  intro i hi
  cases i with
  | zero => exact h
  | succ i => exact g.live i (Nat.lt_of_succ_lt_succ hi)

variable {q r p : Nat} (back : Bool) (X : Table q p) (Y : Table r p) (i : Key q r)

def start (n : Nat) (o : Word) : State back :=
  .more (Cell.idx i.1.val) (Cell.idx i.2.val) (place (Stack.unary n))
    (place (Rows.menus X)) (place (Rows.menus Y)) (Sweep.width r) (place o)

def finish (o : Word) : State back :=
  .point (Local.install (Script.exitAt Framed.write
    (Framed.ready {} (putHeader i.1.val []) (putHeader i.2.val []) r o)))

def cost (n : Nat) := n*(Sweep.time back X Y+2) + (2*(Cell.readTime i+1)+1)

theorem one (n : Nat) (o : Word) {t : Nat} {s : State back}
    (tail : (machine back).First (start back X Y i n (push (cycleBits X Y back) o)) t s) :
    (machine back).First (start back X Y i (n+1) o) (Sweep.time back X Y+1+t+1) s := by
  have g := Sweep.first back X Y o
  have a : Sweep.stopped (Sweep.finish back X Y (push (cycleBits X Y back) o)) = true := g.stop
  let f := State.stage (back := back) (Cell.idx i.1.val) (Cell.idx i.2.val) (place (Stack.unary n))
  have b : (machine back).tick (f (Sweep.finish back X Y (push (cycleBits X Y back) o))) =
      start back X Y i n (push (cycleBits X Y back) o) := by
    simp only [machine,f,tick,a,if_true]
    rfl
  rw [← b] at tail
  have h := g.thenRun (machine back) f (link _ _ _) (fun _ => rfl) tail
  apply next rfl
  rw [start,tick,Stack.unary,Physical.top,Physical.pop]
  exact h

theorem first (n k : Nat) :
    (machine back).First (start back X Y i n (rounds X Y back k).reverse) (cost back X Y i n)
      (finish back i (push ((Expr.read i).bits addr) (rounds X Y back (k+n)).reverse)) := by
  induction n generalizing k with
  | zero =>
    have g := Script.physical (Framed.read {} [] [] r i.1.val i.2.val (rounds X Y back k).reverse)
    rw [show Framed.bits r i.1.val i.2.val = (Expr.read i).bits addr by
      rw [Expr.bits,rowMajor]; rfl] at g
    rw [cost,Nat.zero_mul,Nat.zero_add]
    exact next rfl (Initial.transport g (machine back) State.point (fun _ _ => rfl) (fun _ => rfl))
  | succ n ih =>
    have g := ih (k+1)
    rw [rounds,List.reverse_append,show k+1+n = k+n.succ by omega] at g
    rw [show cost back X Y i (n+1) = Sweep.time back X Y+1+cost back X Y i n+1 by
      unfold cost; rw [Nat.succ_mul]; omega]
    exact one back X Y i n _ g

theorem generated :
    (machine back).First (start back X Y i (q*r) (startBits X Y).reverse)
      (cost back X Y i (q*r)) (finish back i (program X Y back i.1 i.2).reverse) := by
  have g := first back X Y i (q*r) 0
  rw [Nat.zero_add] at g
  rw [program,List.reverse_append]
  exact g

end ATL.Encoding.Listed.Relation.VM.Stages
