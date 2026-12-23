import ATL.Encoding.ArrivalCommonCovers

/-! Factor one pipeline tick through finite control and the symbols
currently under the heads. Commands can address only a local cell.
The right stack is shared by the two work banks and is never updated
by both in a single instruction. -/
namespace ATL.Encoding.Listed.Forward.Common.Pipeline
open Physical Complexity

structure Control where
  gate : Gate.Phase
  main : Engine.Phase
  second : Option (Local.Phase Writer.PC)

structure Reading where
  control : Control
  input : Symbol 0
  main : Engine.Deck Cell
  second : Stack.Bank Cell

def inspect (x : System) : Reading :=
  let a := x.upstream
  let e := a.back
  ⟨⟨a.phase,e.phase,x.phase⟩,a.front.tape a.front.head,
    ⟨Feed.map Physical.scan e.work,RowMachine.map Physical.scan e.tapes⟩,
    readAll (join x.extras e.work.input)⟩

def final (c : Control) : Bool :=
  match c.second with
  | none => false
  | some q => Local.stopped Writer.prog q

theorem final_eq (x : System) : halted x = final (inspect x).control := by
  cases x with
  | mk g e q => cases q <;> rfl

inductive Action where
  | stay
  | input (next : Gate.Phase) (move : Motion)
  | load (next : Gate.Phase) (move : Motion) (op : Command)
  | main (next : Engine.Phase) (ops : Engine.Deck Command)
  | switch
  | second (next : Local.Phase Writer.PC) (ops : Stack.Bank Command)

def act (x : System) (a : Action) : System :=
  let g := x.upstream
  let c := g.front
  let e := g.back
  match a with
  | .stay => x
  | .input q m =>
    {x with upstream := {g with phase := q, front := {c with head := c.head + m.offset}}}
  | .load q m z =>
    ⟨⟨q,{c with head := c.head + m.offset},Gate.replace e (move e.work.input z)⟩,
      x.extras,x.phase⟩
  | .main q z =>
    let t := Feed.zip move e.work z.aux
    let d := RowMachine.zip move e.tapes z.data
    {x with upstream := {g with back := ⟨q,t,d⟩}}
  | .switch => {x with phase := some (.fetch .players)}
  | .second q z =>
    store g ⟨q,zipBank move (join x.extras e.work.input) z⟩

def mainAction (q : Engine.Phase) (s : Engine.Deck Cell) : Action :=
  match q with
  | .fetch p =>
    if p == .done then .stay else
      let z := Engine.rule p s
      .main (.commit z.1 z.2)
        ⟨Feed.zip beginOp z.2.aux s.aux,RowMachine.zip beginOp z.2.data s.data⟩
  | .commit p z =>
    .main (.fetch p) ⟨Feed.zip endOp z.aux s.aux,RowMachine.zip endOp z.data s.data⟩

def secondAction (q : Local.Phase Writer.PC) (s : Stack.Bank Cell) : Action :=
  match q with
  | .fetch p =>
    if Writer.prog.final p then .stay else
      let z := Writer.prog.rule p s
      .second (.commit z.1 z.2) (zipBank beginOp z.2 s)
  | .commit p z => .second (.fetch p) (zipBank endOp z s)

def instruction (r : Reading) : Action :=
  match r.control.second with
  | some q => secondAction q r.second
  | none =>
    match r.control.gate with
    | .check | .reject => .stay
    | .seek =>
      match r.input with
      | .input _ => .input .seek .right
      | .blank => .input .copy .left
      | .work _ => .input .reject .stay
    | .copy =>
      match r.input with
      | .input b => .load (.write b) .left ⟨r.main.aux.input,.right⟩
      | .blank => .input .engine .stay
      | .work _ => .input .reject .stay
    | .write b => .load .copy .stay ⟨some b,.stay⟩
    | .engine =>
      if Engine.halted r.control.main then .switch else mainAction r.control.main r.main

end ATL.Encoding.Listed.Forward.Common.Pipeline
