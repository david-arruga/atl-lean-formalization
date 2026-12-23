import ATL.Encoding.ArrivalCommonPass

/-! A uniform two-pass stack program over the ordinary dictionary.
All widths and loop bounds live on tapes. The search stops after the first
singleton, or at the end of the player counter. The second pass consumes
the row. Both passes restore the reusable counters. -/
namespace ATL.Encoding.Listed.Forward.Common.Scanner
open Physical Stack Stack.Op

/-- Search saves every input bit. During emission only inline menus are copied. -/
structure Job where
  search : Bool
  single : Bool
  deriving Repr, DecidableEq

def Job.copy (j : Job) := j.search == j.single

inductive PC where
  | rows
  | labels (search : Bool)
  | restoreLabels (search : Bool)
  | players (search : Bool)
  | test (search : Bool)
  | outer (j : Job)
  | proposals (j : Job)
  | inner (j : Job)
  | targets (j : Job)
  | bits (j : Job)
  | reset (j : Job)
  | restorePlayers (search : Bool)
  | rewind
  | flush
  | done
  deriving Repr, DecidableEq

def Job.next (j : Job) : PC :=
  if j.search && j.single then .restorePlayers true else .players j.search

structure Bank (α : Type) where
  src : α
  trail : α
  buf : α
  out : α
  rows : α
  labels : α
  oldLabels : α
  players : α
  oldPlayers : α
  actions : α
  targets : α
  width : α
  spent : α
  deriving Repr, DecidableEq

def map (f : α → β) (x : Bank α) : Bank β :=
  ⟨f x.src, f x.trail, f x.buf, f x.out, f x.rows, f x.labels, f x.oldLabels,
    f x.players, f x.oldPlayers, f x.actions, f x.targets, f x.width, f x.spent⟩

def zip (f : α → β → γ) (x : Bank α) (y : Bank β) : Bank γ :=
  ⟨f x.src y.src, f x.trail y.trail, f x.buf y.buf, f x.out y.out,
    f x.rows y.rows, f x.labels y.labels, f x.oldLabels y.oldLabels,
    f x.players y.players, f x.oldPlayers y.oldPlayers, f x.actions y.actions,
    f x.targets y.targets, f x.width y.width, f x.spent y.spent⟩

def idle : Bank Op :=
  ⟨keep,keep,keep,keep,keep,keep,keep,keep,keep,keep,keep,keep,keep⟩

def takeBit (save emit b : Bool) : Bank Op :=
  { idle with src := pop, trail := if save then push b else keep, buf := if emit then push b else keep }

def rule (q : PC) (s : Bank Cell) : PC × Bank Op :=
  let b := s.src.getD false
  match q with
  | .rows =>
    if s.rows.isSome then (.labels true,{ idle with rows := pop }) else (.done,idle)
  | .labels a =>
    if s.labels.isSome then
      (q,{ takeBit a a b with labels := pop, oldLabels := push true })
    else (.restoreLabels a,idle)
  | .restoreLabels a =>
    if s.oldLabels.isSome then (q,{ idle with oldLabels := pop, labels := push true })
    else (.players a,idle)
  | .players a =>
    if s.players.isSome then
      (.test a,{ takeBit a false b with players := pop, oldPlayers := push true, actions := push true })
    else (.restorePlayers a,{ idle with buf := if a then push false else keep })
  | .test a =>
    -- The first count bit was true. Peek at the second, delaying output
    -- of the first bit until we know whether the slot is a reference.
    (.outer ⟨a,!b⟩,{ idle with buf := if a then keep else push b })
  | .outer j =>
    let cmd := takeBit j.search (!j.search && !j.single) b
    if b then (q,{ cmd with actions := push true }) else (.proposals j,cmd)
  | .proposals j =>
    if s.actions.isSome then (.inner j,{ idle with actions := pop }) else (j.next,idle)
  | .inner j =>
    let cmd := takeBit j.search j.copy b
    if b then (q,{ cmd with targets := push true }) else (.targets j,cmd)
  | .targets j =>
    if s.targets.isSome then (.bits j,{ idle with targets := pop }) else (.proposals j,idle)
  | .bits j =>
    if s.width.isSome then
      (q,{ takeBit j.search j.copy b with width := pop, spent := push true })
    else (.reset j,idle)
  | .reset j =>
    if s.spent.isSome then (q,{ idle with spent := pop, width := push true })
    else (.targets j,idle)
  | .restorePlayers a =>
    if s.oldPlayers.isSome then (q,{ idle with oldPlayers := pop, players := push true })
    else (if a then .rewind else .flush,idle)
  | .rewind =>
    match s.trail with
    | some c => (q,{ idle with trail := pop, src := push c })
    | none => (.labels false,idle)
  | .flush =>
    match s.buf with
    | some c => (q,{ idle with buf := pop, out := push c })
    | none => (.rows,idle)
  | .done => (q,idle)

structure State where
  pc : PC
  store : Bank Word
  deriving Repr, DecidableEq

def step (x : State) : State :=
  let z := rule x.pc (map List.head? x.store)
  ⟨z.1,zip Stack.update z.2 x.store⟩

def run : Nat → State → State
  | 0,x => x
  | n+1,x => run n (step x)

theorem add (m n : Nat) (x : State) : run (m+n) x = run n (run m x) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add,run,ih]; rfl

/-- A proof-side view of the persistent counters and previous output. -/
structure Frame where
  out : Word
  rows : Nat
  labels : Nat
  players : Nat
  used : Nat
  width : Nat

structure Log where
  trail : Word
  buf : Word

def record (flag : Bool) (x y : Word) : Word :=
  if flag then x.reverse ++ y else y

def Log.write (l : Log) (save emit : Bool) (x : Word) : Log :=
  ⟨record save x l.trail, record emit x l.buf⟩

theorem write_nil (l : Log) (a b : Bool) : l.write a b [] = l := by
  simp [Log.write,record]

theorem write_append (l : Log) (a b : Bool) (x y : Word) :
    (l.write a b x).write a b y = l.write a b (x ++ y) := by
  cases a <;> cases b <;> simp [Log.write,record]

def state (q : PC) (d : Frame) (s : Word) (l : Log) (actions targets : Nat)
    (spent : Nat := 0) (oldLabels : Nat := 0) : State :=
  ⟨q, s, l.trail, l.buf, d.out, unary d.rows, unary d.labels, unary oldLabels,
    unary d.players, unary d.used, unary actions, unary targets, unary d.width, unary spent⟩

end ATL.Encoding.Listed.Forward.Common.Scanner
