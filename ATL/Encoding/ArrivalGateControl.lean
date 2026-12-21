import ATL.Encoding.ArrivalBareInterface

/-! An optional front end for arbitrary query-bearing words. One standard
machine tape validates first. The thirty binary tapes start blank. -/
namespace ATL.Encoding.Listed.Forward.Gate
open Complexity
variable {n a : Nat}

inductive Phase where
  | check | seek | copy | write (b : Bool) | engine | reject
  deriving Repr, DecidableEq

structure System (n a : Nat) where
  phase : Phase
  front : Config n a
  back : Engine.System

def loaded (w : Word) := Engine.install (Engine.boot w)

def start (M : Machine n a) (w : Word) : System n a := ⟨.check,M.initial w,loaded []⟩

def replace (s : Engine.System) (t : Physical.Tape) : Engine.System :=
  { s with work := { s.work with input := t } }

def tick (M : Machine n a) (s : System n a) : System n a :=
  let c := s.front
  let t := s.back.work.input
  match s.phase with
  | .check =>
    match M.answer c.control with
    | none => { s with front := M.tick c }
    | some false => { s with phase := .reject }
    | some true => { s with phase := .seek }
  | .seek =>
    match c.tape c.head with
    | .input _ => { s with front := { c with head := c.head+1 } }
    | .blank => ⟨.copy,{ c with head := c.head-1 },s.back⟩
    | .work _ => { s with phase := .reject }
  | .copy =>
    match c.tape c.head with
    | .input b => ⟨.write b,{ c with head := c.head-1 },
        replace s.back (Physical.move t ⟨Physical.scan t,.right⟩)⟩
    | .blank => { s with phase := .engine }
    | .work _ => { s with phase := .reject }
  | .write b => ⟨.copy,c,replace s.back (Physical.move t ⟨some b,.stay⟩)⟩
  | .engine => { s with back := Engine.pulse s.back }
  | .reject => s

def run (M : Machine n a) : Nat → System n a → System n a
  | 0,s => s
  | t+1,s => run M t (tick M s)

def answer (s : System n a) : Option Bool :=
  match s.phase with
  | .reject => some false
  | .engine => if Engine.halted s.back.phase then some true else none
  | _ => none

theorem add (M : Machine n a) (t u : Nat) (s : System n a) :
    run M (t+u) s = run M u (run M t s) := by
  induction t generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ t ih => rw [Nat.succ_add,run,run,ih]

end ATL.Encoding.Listed.Forward.Gate
