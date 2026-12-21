import ATL.Encoding.ListedProjectCut
import ATL.Encoding.ArrivalBareComparison

namespace ATL.Encoding.Listed.Wire.Pull.Project.Model
open Forward Stack
variable {k p q : Nat}

open RowMachine (Deck waitOp liftCore read issue)

/-! Fixed finite control for complete listed models. The five outer
stacks carry label, player and row counts, source and output. -/
inductive Mode where
  | players | atoms | states | gauge (p : Gauge.PC) | point | restore
  | loop | labels | back | count | reset
  | cut (p : Prep.Mode) | menus | arities | write | flip
  | pipe (p : Pipe.Mode) | erase | reverse
  | resolve (p : Resolve.CPU) | done | fault
  deriving DecidableEq, Repr

def gaugeWire (s : Deck α) : Deck α :=
  {s with core := {s.core with menu := s.copy},copy := s.core.menu}
def cutWire (s : Deck α) : Deck α :=
  {s with core := {s.core with menu := s.field},field := s.core.menu}
def resolveWire (s : Deck α) : Deck α :=
  {s with core := {s.core with player := s.address,right := s.core.width,width := s.core.right,out := s.result},address := s.core.player,result := s.core.out}

def invoke (P : Local.Program Q) (tag : Q → Mode) (wire : Deck Cell → Deck Cell)
    (cmd : Deck Op → Deck Op) (p : Q) (exit : Mode) (s : Deck Cell) :=
  if P.final p then (exit,waitOp) else
    let r := P.rule p (wire s).core
    (tag r.1,cmd (liftCore r.2))

def copy (b : Bool) : Deck Op := {waitOp with field := .pop,result := .push b}

def control (m : Mode) (s : Deck Cell) : Mode × Deck Op :=
  let c := s.core
  match m with
  | .players => match s.field with
    | some true => (.players,{copy true with address := .push true})
    | _ => (.atoms,copy false)
  | .atoms => match s.field with
    | some true => (.atoms,{copy true with labels := .push true})
    | _ => (.states,copy false)
  | .states => match s.field with
    | some true => (.states,{copy true with copy := .push true})
    | _ => (.gauge .skip,copy false)
  | .gauge p => invoke (Gauge.prog .source) .gauge gaugeWire gaugeWire p .point s
  | .point => match c.width with
    | none => (.restore,waitOp)
    | some _ => (.point,{copy (s.field.getD false) with core := {idle with width := .pop,spent := .push true}})
  | .restore => match c.spent with
    | none => (.loop,waitOp)
    | some _ => (.restore,liftCore {idle with width := .push true,spent := .pop})
  | .loop => match s.copy with
    | none => (.done,waitOp)
    | some _ => (.labels,{waitOp with copy := .pop})
  | .labels => match s.labels with
    | none => (.back,waitOp)
    | some _ => (.labels,{copy (s.field.getD false) with labels := .pop,core := {idle with spent := .push true}})
  | .back => match c.spent with
    | none => (.count,waitOp)
    | some _ => (.back,{waitOp with labels := .push true,core := {idle with spent := .pop}})
  | .count => match s.address with
    | none => (.reset,waitOp)
    | some _ => (.count,{waitOp with address := .pop,core := {idle with spent := .push true,size := .push true}})
  | .reset => match c.spent with
    | none => (.cut (.fetch .load),waitOp)
    | some _ => (.reset,{waitOp with address := .push true,core := {idle with spent := .pop}})
  | .cut p => invoke Cut.prog .cut cutWire cutWire p .menus s
  | .menus => match c.left with
    | none => (.arities,waitOp)
    | some b => (.menus,liftCore {idle with left := .pop,menu := .push b})
  | .arities => match c.right with
    | none => (.write,waitOp)
    | some b => (.arities,liftCore {idle with right := .pop,pending := .push b})
  | .write => match c.pending with
    | none => (.flip,waitOp)
    | some b => (.write,{waitOp with result := .push b,core := {idle with pending := .pop,right := .push b}})
  | .flip => match c.right with
    | none => (.pipe (.generate .flip),waitOp)
    | some b => (.flip,liftCore {idle with right := .pop,pending := .push b})
  | .pipe p => invoke Pipe.prog .pipe id id p .erase s
  | .erase =>
    if c.menu.isSome then (.erase,liftCore {idle with menu := .pop}) else (.reverse,waitOp)
  | .reverse => match c.out with
    | some b => (.reverse,liftCore {idle with out := .pop,menu := .push b})
    | none => (.resolve (.start,⟨true,.zero⟩),waitOp)
  | .resolve p => invoke Resolve.prog .resolve resolveWire resolveWire p
      (if p.2.valid then .loop else .fault) s
  | .done => (.done,waitOp)
  | .fault => (.fault,waitOp)

abbrev State := Mode × Deck Word
def step (s : State) : State :=
  let z := control s.1 (RowMachine.read s.2)
  (z.1,issue s.2 z.2)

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

end ATL.Encoding.Listed.Wire.Pull.Project.Model
