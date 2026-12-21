import ATL.Encoding.ArrivalHeadQuery

/-! Local stack transitions for one proposal. A natural number represents
a unary stack of marks. A tick tests emptiness or the top and transfers
at most one symbol per stack. The output stack grows in reverse order. -/
namespace ATL.Encoding.Listed.Forward.Head

structure Sink where
  bits : Word
  hits : Nat
  deriving Repr, DecidableEq

def empty : Sink := ⟨[],0⟩

inductive State where
  | header (left right : Word) (q : Query) (width size : Nat) (out : Sink)
  | body (left right : Word) (q : Query) (width size : Nat) (out : Sink)
  | tag (left right : Word) (q : Query) (width spent : Nat) (out : Sink)
  | reset (left right : Word) (q : Query) (width spent : Nat) (out : Sink)
  | rewind (left right : Word) (q : Query) (width : Nat) (out : Sink)
  | done (cache : Word) (q : Query) (width : Nat) (out : Sink)
  | fault
  deriving Repr, DecidableEq

open State

def step : State → State
  | header l [] q w 0 o => rewind l [] q w o
  | header l (true::r) q w n o => header (true::l) r q w (n+1) o
  | header l (false::r) q w n o => body (false::l) r q w n o
  | body l r q w 0 o => tag l r q w 0 (if answer q then ⟨o.bits,o.hits+1⟩ else o)
  | body l (b::r) q w (n+1) o => body (b::l) r (feed q b) w n o
  | tag l r q 0 s o => reset l r q 0 s o
  | tag l (b::r) q (w+1) s o =>
    tag (b::l) r q w (s+1) (if answer q then ⟨b::o.bits,o.hits⟩ else o)
  | reset l r q w (s+1) o => reset l r q (w+1) s o
  | reset l r q w 0 o =>
    match q.usedPlayer,q.usedAction with
    | a+1,_ => reset l r { q with player := q.player+1, usedPlayer := a } w 0 o
    | 0,i+1 => reset l r { q with action := q.action+1, usedAction := i } w 0 o
    | 0,0 => header l r { q with result := none } w 0 o
  | rewind (b::l) r q w o => rewind l (b::r) q w o
  | rewind [] r q w o => done r q w o
  | done r q w o => done r q w o
  | _ => fault

def run : Nat → State → State
  | 0,x => x
  | n+1,x => run n (step x)

theorem add (m n : Nat) (x : State) : run (m+n) x = run n (run m x) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add,run,run,ih]

theorem stable (n : Nat) (r : Word) (q : Query) (w : Nat) (o : Sink) :
    run n (done r q w o) = done r q w o := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem return_head (l r : Word) (q : Query) (w : Nat) (o : Sink) :
    run (l.length+1) (rewind l r q w o) = done (l.reverse ++ r) q w o := by
  induction l generalizing r with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons,run,step,ih,List.reverse_cons,List.append_assoc]
    rfl

end ATL.Encoding.Listed.Forward.Head
