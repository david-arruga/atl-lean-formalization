import ATL.Encoding.ArrivalEngineWiring

/-! Finite control for a validated input. The rule inspects thirty top
symbols. Switching control never copies a whole stack. -/
namespace ATL.Encoding.Listed.Forward.Engine
open Stack Op

inductive PC where
  | pilot (q : Pilot.PC)
  | prime (q : Prime.PC)
  | preamble (q : Preamble.PC)
  | feed (q : Feed.PC)
  | rows | refs | done
  deriving Repr, DecidableEq

def rule : PC → Deck (Option Bool) → PC × Deck Op
  | .pilot q,h =>
    if Pilot.prog.final q then (.prime (.count .next),waitOp) else
      let z := Pilot.rule q (unpilot h)
      (.pilot z.1,pilot z.2 keep)
  | .prime q,h =>
    if Prime.prog.final q then (.preamble .capacity,waitOp) else
      let z := Prime.rule q (unprime h)
      (.prime z.1,prime z.2 keep keep keep keep keep)
  | .preamble q,h =>
    if Preamble.prog.final q then (.feed .next,waitOp) else
      let z := Preamble.rule q (unpreamble h)
      (.preamble z.1,preamble z.2 keep keep keep keep keep keep keep)
  | .feed q,h =>
    if q == .done then (.rows,waitOp) else
      let z := Feed.rule q h.aux h.data
      (.feed z.1,⟨z.2.1,z.2.2⟩)
  | .rows,h =>
    match h.data.result with
    | none => (.refs,waitOp)
    | some b => (.rows,⟨{ Feed.idleAux with input := push b },
        { RowMachine.waitOp with result := pop }⟩)
  | .refs,h =>
    match h.aux.refs with
    | none => (.done,waitOp)
    | some b => (.refs,⟨{ Feed.idleAux with input := push b, refs := pop },RowMachine.waitOp⟩)
  | .done,_ => (.done,waitOp)

structure State where
  pc : PC
  store : Deck Word
  deriving Repr, DecidableEq

def step (x : State) : State :=
  let z := rule x.pc (read x.store)
  ⟨z.1,issue x.store z.2⟩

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
    change pc = _ at h
    subst pc
    induction n with
    | zero => rfl
    | succ n ih => exact ih

end ATL.Encoding.Listed.Forward.Engine
