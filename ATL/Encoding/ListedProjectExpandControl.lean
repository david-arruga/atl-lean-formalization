import ATL.Encoding.ListedProjectComparison

namespace ATL.Encoding.Listed.Wire.Pull.Project.Expand
open Forward Stack
variable {k p q : Nat}
open Engine (Deck waitOp)
open Feed (idleAux)

/-! Materialize a shared ATS as ordinary listed fields. The two
identifier widths need not coincide. Archive only the dictionary
prefix through the selected row, then return to the first label. -/
inductive Mode where
  | players | atoms | states | keys | gauge (key : Bool) (p : Gauge.PC)
  | point | restore | split | refs | recover | flip
  | next | index | reset | borrow (b : Bool) | returnDigits (b : Bool)
  | labels (b : Bool) | back (b : Bool) | count (b : Bool) | refill (b : Bool)
  | cut (b : Bool) (p : Prep.Mode) | menus (b : Bool) | labelBits (b : Bool)
  | clear (b : Bool) | send (b : Bool) | erase | rewind | done
  deriving Repr, DecidableEq

def gaugeWire (key : Bool) (s : Deck α) : Deck α :=
  if key then
    ⟨{s.aux with acc := s.data.core.menu,width := s.data.core.width},
     {s.data with core := {s.data.core with menu := s.aux.acc,width := s.aux.width}}⟩
  else ⟨s.aux,Model.gaugeWire s.data⟩

def take (b : Bool) : Deck Op :=
  ⟨{idleAux with input := .push b},{RowMachine.waitOp with field := .pop}⟩

def core (c : Stack.Bank Op) : Deck Op := ⟨idleAux,RowMachine.liftCore c⟩
def aux (c : Feed.Aux Op) : Deck Op := ⟨c,RowMachine.waitOp⟩

def rule (m : Mode) (s : Deck Cell) : Mode × Deck Op :=
  let a := s.aux
  let d := s.data
  let c := d.core
  let b := d.field.getD false
  let t := take b
  match m with
  | .players => if b then (.players,⟨t.aux,{t.data with address := .push true}⟩) else (.atoms,t)
  | .atoms => if b then (.atoms,⟨t.aux,{t.data with labels := .push true}⟩) else (.states,t)
  | .states => if b then (.states,⟨t.aux,{t.data with copy := .push true}⟩) else (.keys,t)
  | .keys => if b then (.keys,⟨{idleAux with acc := .push true},t.data⟩)
    else (.gauge true .skip,⟨idleAux,t.data⟩)
  | .gauge f p =>
    if (Gauge.prog .source).final p then (if f then .gauge false .skip else .point,waitOp)
    else
      let z := Gauge.rule .source p (gaugeWire f s).data.core
      (.gauge f z.1,gaugeWire f (core z.2))
  | .point => if c.width.isSome then
      (.point,⟨t.aux,{t.data with core := {idle with width := .pop,spent := .push true}}⟩)
    else (.restore,waitOp)
  | .restore => if c.spent.isSome then
      (.restore,core {idle with width := .push true,spent := .pop})
    else (.split,waitOp)
  | .split => if d.copy.isSome then (.refs,⟨idleAux,{RowMachine.waitOp with copy := .pop}⟩)
    else (.flip,waitOp)
  | .refs => if a.width.isSome then
      (.refs,⟨{idleAux with width := .pop,mask := .push true,temp := .push b},t.data⟩)
    else (.recover,waitOp)
  | .recover => if a.mask.isSome then
      (.recover,aux {idleAux with width := .push true,mask := .pop})
    else (.split,waitOp)
  | .flip => match a.temp with
    | none => (.next,waitOp)
    | some x => (.flip,aux {idleAux with temp := .pop,refs := .push x})
  | .next => (if a.refs.isSome then .index else .done,waitOp)
  | .index => if a.width.isSome then
      (.index,aux {idleAux with refs := .pop,agents := .push (a.refs.getD false),width := .pop,mask := .push true})
    else (.reset,waitOp)
  | .reset => if a.mask.isSome then
      (.reset,aux {idleAux with width := .push true,mask := .pop})
    else (.borrow true,waitOp)
  | .borrow f => match a.agents with
    | none => (.returnDigits f,waitOp)
    | some x => (.borrow (f && !x),aux {idleAux with agents := .pop,used := .push (x ^^ f)})
  | .returnDigits f => match a.used with
    | none => (.labels f,waitOp)
    | some x => (.returnDigits f,aux {idleAux with agents := .push x,used := .pop})
  | .labels f => if d.labels.isSome then
      (.labels f,⟨idleAux,{RowMachine.waitOp with labels := .pop,field := .pop,result := .push b,core := {idle with spent := .push true}}⟩)
    else (.back f,waitOp)
  | .back f => if c.spent.isSome then
      (.back f,⟨idleAux,{RowMachine.waitOp with labels := .push true,core := {idle with spent := .pop}}⟩)
    else (.count f,waitOp)
  | .count f => if d.address.isSome then
      (.count f,⟨idleAux,{RowMachine.waitOp with address := .pop,core := {idle with spent := .push true,size := .push true}}⟩)
    else (.refill f,waitOp)
  | .refill f => if c.spent.isSome then
      (.refill f,⟨idleAux,{RowMachine.waitOp with address := .push true,core := {idle with spent := .pop}}⟩)
    else (.cut f (.fetch .load),waitOp)
  | .cut f p =>
    let z := Model.invoke Cut.prog Model.Mode.cut Model.cutWire Model.cutWire p .menus d
    if Cut.prog.final p then (.menus f,waitOp)
    else (.cut f (Cut.prog.rule p (Model.cutWire d).core).1,⟨idleAux,z.2⟩)
  | .menus f => match c.left with
    | none => (.labelBits f,waitOp)
    | some x => (.menus f,⟨{idleAux with product := .push x},RowMachine.liftCore {idle with left := .pop}⟩)
  | .labelBits f => match d.result with
    | none => (.clear f,waitOp)
    | some x => (.labelBits f,⟨{idleAux with product := .push x},{RowMachine.waitOp with result := .pop}⟩)
  | .clear f => if c.right.isSome then (.clear f,core {idle with right := .pop})
    else (.send f,waitOp)
  | .send f => match a.product with
    | none => (if f then .erase else .borrow true,waitOp)
    | some x => (.send f,aux {idleAux with product := .pop,rows := .push x,input := if f then .push x else .keep})
  | .erase => if a.agents.isSome then (.erase,aux {idleAux with agents := .pop}) else (.rewind,waitOp)
  | .rewind => match a.rows with
    | none => (.next,waitOp)
    | some x => (.rewind,⟨{idleAux with rows := .pop},{RowMachine.waitOp with field := .push x}⟩)
  | .done => (.done,waitOp)

abbrev State := Mode × Deck Word
def step (s : State) : State :=
  let y := rule s.1 (Engine.read s.2)
  (y.1,Engine.issue s.2 y.2)

def run : Nat → State → State
  | 0,s => s
  | n+1,s => run n (step s)

theorem add (x : State) (n t : Nat) : run (n+t) x = run t (run n x) := by
  induction n generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add,run,run,ih]

theorem join {x y z : State} {n t : Nat} (h : run n x = y) (g : run t y = z) :
    run (n+t) x = z := by rw [add,h,g]

theorem more {x y : State} {n : Nat} (h : run n (step x) = y) : run (n+1) x = y := h

end ATL.Encoding.Listed.Wire.Pull.Project.Expand
