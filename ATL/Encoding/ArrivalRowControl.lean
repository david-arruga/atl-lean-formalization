import ATL.Encoding.ArrivalRowBank

/-! A single finite control for a dictionary row. The three nested
controls return to their caller through one explicit transition each. -/
namespace ATL.Encoding.Listed.Forward.RowMachine
open Stack Op

inductive PC where
  | labels | reverse | duplicate
  | generate (q : Layer.PC)
  | tag (q : Ticket.PC)
  | emit (q : CPU)
  | erase | clear | done
  deriving Repr, DecidableEq

def rule : PC → Deck (Option Bool) → PC × Deck Op
  | .labels,h =>
    match h.labels with
    | some b => (.labels,{ waitOp with labels := pop, result := push b })
    | none => (.reverse,waitOp)
  | .reverse,h =>
    match h.core.pending with
    | some b => (.reverse,liftCore { idle with pending := pop, menu := push b })
    | none => (.duplicate,waitOp)
  | .duplicate,h =>
    match h.core.menu with
    | some b => (.duplicate,{ waitOp with
        core := { idle with pending := push b, menu := pop }, copy := push b })
    | none => (.generate .flip,waitOp)
  | .generate q,h =>
    if Layer.prog.final q then (.tag .header,waitOp) else
      let z := Layer.rule q h.core
      (.generate z.1,liftCore z.2)
  | .tag q,h =>
    if Ticket.prog.final q then (.emit ⟨.load,none⟩,waitOp) else
      let z := Ticket.rule q (tagWire h).core
      (.tag z.1,tagWire (liftCore z.2))
  | .emit q,h =>
    if q.mode == .done then (.erase,waitOp) else
      let z := Stack.rule q (menuWire h).core
      (.emit z.1,menuWire (liftCore z.2))
  | .erase,h =>
    match h.core.right with
    | some _ => (.erase,liftCore { idle with right := pop })
    | none => (.clear,waitOp)
  | .clear,h =>
    match h.core.player with
    | some _ => (.clear,liftCore { idle with player := pop })
    | none => (.done,waitOp)
  | .done,_ => (.done,waitOp)

structure State where
  pc : PC
  data : Deck Word
  deriving Repr, DecidableEq

def step (x : State) : State :=
  let z := rule x.pc (read x.data)
  ⟨z.1, issue x.data z.2⟩

def run : Nat → State → State
  | 0,x => x
  | n+1,x => run n (step x)

theorem add (m n : Nat) (x : State) :
    run (m+n) x = run n (run m x) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add,run,run,ih]

theorem fixed {x : State} (h : x.pc = .done) (n : Nat) : run n x = x := by
  cases x with
  | mk pc d =>
    change pc = .done at h
    subst pc
    induction n with
    | zero => rfl
    | succ n ih => exact ih

end ATL.Encoding.Listed.Forward.RowMachine
