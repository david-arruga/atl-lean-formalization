import ATL.Encoding.RelationLabelWriter

/-! Emit the complete initial matrix program from two dense fields.
The outer loop holds the left label, rewinds the full right field after
each row and restores the left field after the last row. -/
namespace ATL.Encoding.Listed.Relation.VM.Seed
open Forward Stack

inductive PC where
  | start | width | row | col | cell (p : LabelWriter.PC)
  | advance (right : Bool) | restore (right : Bool)
  | rewind (right : Bool) | count (right : Bool)
  | barrier (i : Fin 4) | done
  deriving DecidableEq, Repr

def rule (p : PC) (h : Bank (Option Bool)) : PC × Bank Op :=
  match p with
  | .start => (.width,{idle with menu := .push false})
  | .width => if h.hits.isSome then (p,{idle with hits := .pop,menu := .push true}) else (.row,idle)
  | .row => if h.player.isSome then
      (.col,{idle with player := .pop,pending := .push true}) else (.rewind false,idle)
  | .col => if h.usedPlayer.isSome then
      (.cell .read,{idle with usedPlayer := .pop,size := .push true}) else (.rewind true,idle)
  | .cell q => if LabelWriter.prog.final q then (.advance true,idle) else
      let z := LabelWriter.rule q h
      (.cell z.1,z.2)
  | .advance b =>
    if h.menu == some true then
      let z : Bank Op := {idle with menu := .pop,bits := .push true}
      if b then (p,{z with right := .pop,usedAction := .push (h.right.getD false)})
      else (p,{z with left := .pop,action := .push (h.left.getD false)})
    else (.restore b,idle)
  | .restore b =>
    if h.bits.isSome then (p,{idle with bits := .pop,menu := .push true})
    else (if b then .col else .row,idle)
  | .rewind true => match h.usedAction with
    | some a => (p,{idle with usedAction := .pop,right := .push a})
    | none => (.count true,idle)
  | .rewind false => match h.action with
    | some a => (p,{idle with action := .pop,left := .push a})
    | none => (.count false,idle)
  | .count true => if h.size.isSome then
      (p,{idle with size := .pop,usedPlayer := .push true}) else (.advance false,idle)
  | .count false => if h.pending.isSome then
      (p,{idle with pending := .pop,player := .push true}) else (.barrier 0,idle)
  | .barrier i => (if h : i.val+1 < 4 then .barrier ⟨i.val+1,h⟩ else .done,
      {idle with out := .push true})
  | .done => (.done,idle)

def prog : Local.Program PC := ⟨rule,fun p => p == .done⟩

structure Frame where
  q : Nat
  r : Nat
  i : Nat
  j : Nat
  l : Word
  h : Word

def hold (f : Frame) (s : Bank Word) : Bank Word :=
  {s with
    player := unary f.q, usedPlayer := unary f.r, pending := unary f.i, size := unary f.j
    action := f.l, usedAction := f.h}

def embed (f : Frame) (s : Local.State LabelWriter.PC) : Local.State PC :=
  ⟨.cell s.pc,hold f s.data⟩

theorem untouched (f : Frame) (p : LabelWriter.PC) (d : Bank Word) :
    LabelWriter.rule p (top (hold f d)) = LabelWriter.rule p (top d) ∧
    applyOps (hold f d) (LabelWriter.rule p (top d)).2 =
      hold f (applyOps d (LabelWriter.rule p (top d)).2) := by
  cases p <;> try exact ⟨rfl,rfl⟩
  case read =>
    obtain ⟨m,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := d
    cases m with
    | nil => exact ⟨rfl,rfl⟩
    | cons b m => cases b <;> exact ⟨rfl,rfl⟩
  case restore =>
    simp only [LabelWriter.rule,top,hold]
    cases d.width.head? <;> exact ⟨trivial,rfl⟩

theorem link (f : Frame) (s : Local.State LabelWriter.PC)
    (h : LabelWriter.prog.final s.pc = false) :
    Local.step prog (embed f s) = embed f (Local.step LabelWriter.prog s) := by
  obtain ⟨a,b⟩ := untouched f s.pc s.data
  simp only [Local.step,prog,rule,embed,h,Bool.false_eq_true,if_false,a,b]
  rfl

def st (u : PC) (f : Frame) (p : Nat) (x y o : Word) (b : Nat := 0) : Local.State PC :=
  ⟨u,hold f {uniform [] with menu := putHeader p [],left := x,right := y,out := o,bits := unary b}⟩

end ATL.Encoding.Listed.Relation.VM.Seed
