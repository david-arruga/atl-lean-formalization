import ATL.Encoding.RelationStackFrame

/-! A cell first reads its old value using the two address headers.
The handoff swaps in two menu streams, saving both headers. The
second script writes the clauses and restores the original routing. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck

abbrev CellLane := Port ⊕ Bool

def pairData (x y : Word) : Data Bool := fun b => if b then y else x

def saved (l h : Word) (r : Nat) (o x y : Word) :=
  joinData (pack (Framed.ready {} l h r o)) (pairData x y)

def exchange : Plan CellLane
  | .inl i =>
    (some (if i.val = 1 then .inr false else if i.val = 2 then .inr true else .inl i),.keep)
  | .inr b => (some (.inl (if b then 2 else 1)),.keep)

theorem exchange_eq (l h : Word) (r : Nat) (o x y : Word) :
    apply exchange (saved l h r o x y) = saved x y r o l h := by
  funext k
  cases k with
  | inl i =>
    have e : (fun j => apply exchange (saved l h r o x y) (.inl j)) =
        pack (Framed.ready {} x y r o) := by
      rw [← pack_unpack (fun j => _)]
      rfl
    exact congrFun e i
  | inr b => cases b <;> rfl

variable {R : Type} (back : Bool) (next : R)

def oldStage (back : Bool) :=
  framedStage Framed.write (entryPC (Cell.write back)) exchange

def clauseStage := framedStage (Cell.write back) next exchange

def cellStage := splice (oldStage back) (clauseStage back next)

variable {q r p : Nat} (X : Table q p) (Y : Table r p) (i : Key q r) (l h o : Word)

def cellData := saved (putHeader i.1.val []) (putHeader i.2.val []) r o
  (Rows.record (X.menu i.1) ++ l) (Rows.record (Y.menu i.2) ++ h)

def cellSweeps := Cell.readTime i+2+(Cell.time (X.menu i.1) (Y.menu i.2) back+2)

theorem cell_transfer :
    Transfer (cellStage back next) (cellStage back next).start (cellData X Y i l h o)
      (cellSweeps back X Y i) next
      (cellData X Y i l h (Gather.push (Cell.instruction back X Y i) o)) := by
  let x := Rows.record (X.menu i.1) ++ l
  let y := Rows.record (Y.menu i.2) ++ h
  let u := putHeader i.1.val []
  let v := putHeader i.2.val []
  let a := Gather.push ((Expr.read i).bits addr) o
  have g := framed_script (Framed.read {} [] [] r i.1.val i.2.val o)
    (entryPC (Cell.write back)) exchange (pairData x y)
  rw [show Framed.bits r i.1.val i.2.val = (Expr.read i).bits addr by
    rw [Expr.bits,rowMajor]; rfl] at g
  have f := framed_script (Cell.run (X.menu i.1) (Y.menu i.2) back l h a)
    next exchange (pairData u v)
  change Transfer (oldStage back) _ _ _ _ (apply exchange (saved u v r a x y)) at g
  change Transfer (clauseStage back next) _ _ _ _ (apply exchange
    (saved x y r (Gather.push (Cell.tail (X.menu i.1) (Y.menu i.2) back) a) u v)) at f
  rw [exchange_eq] at g f
  rw [Cell.eq,Gather.push_append]
  exact splice_run _ _ g f

theorem cell_time : 2*cellSweeps back X Y i = Cell.ticks back X Y i+3 := by
  unfold cellSweeps Cell.ticks
  omega

theorem cell_bound (N : Nat) (hq : q ≤ N) (hr : r ≤ N)
    (a : VM.Fits (X.menu i.1) N) (b : VM.Fits (Y.menu i.2) N) :
    2*cellSweeps back X Y i ≤ Cell.clock N+3 := by
  rw [cell_time]
  exact Nat.add_le_add_right (Cell.upper back X Y i N hq hr a b) 3

end ATL.Encoding.Listed.Relation.StackSweep
