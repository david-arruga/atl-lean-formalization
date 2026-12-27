import ATL.Complexity.SingleReading

/-! A stack machine for the literal implication grammar. Commands
0b copy b, 10b save a return bit, and 11 finish a leaf. A true return
emits the four zero bits for falsity. A false return resumes the next
subtree. Output accumulates in reverse order. -/
namespace ATL.Complexity.LiteralMachine
open Encoding ATSStack

abbrev Q := Fin 9
abbrev K := Option Bool

def edits (src pending dst : Op Bool) : Edits K Bool
  | none => src
  | some false => pending
  | some true => dst

def program : Program Q K Bool where
  start := 0
  input _ := none
  answer q := if q = 8 then some true else none
  instruction q c :=
    let b := (c none).getD false
    match q.val with
    | 0 => (if b then 2 else 1, edits .pop .stay .stay)
    | 1 => (0, edits .pop .stay (.push b))
    | 2 => (if b then 4 else 3, edits .pop .stay .stay)
    | 3 => (0, edits .pop (.push b) .stay)
    | 4 => match c (some false) with
      | none => (8, edits .stay .stay .stay)
      | some false => (0, edits .stay .pop .stay)
      | some true => (5, edits .stay .pop (.push false))
    | 5 => (6, edits .stay .stay (.push false))
    | 6 => (7, edits .stay .stay (.push false))
    | _ => (4, edits .stay .stay (.push false))

def atState (q : Q) (w p o : Word) : State Q K Bool :=
  ⟨q,fun | none => w | some false => p | some true => o⟩

abbrev Trace := program.Path

def copy (v : Word) := v.flatMap (fun b => [false,b])
def push (b : Bool) : Word := [true,false,b]
def close : Word := [true,true]
def zeros : Word := [false,false,false,false]

variable (w p o : Word)

theorem copyBit (b : Bool) : Trace (atState 0 (false::b::w) p o) 2
    (atState 0 w p (b::o)) := by
  have a : Trace (atState 0 (false::b::w) p o) 1 (atState 1 (b::w) p o) :=
    .step (congrArg (State.mk 1) (by funext i; rcases i with _|(_|_) <;> rfl))
  exact a.trans (.step (congrArg (State.mk 0) (by funext i; rcases i with _|(_|_) <;> rfl)))

theorem copying (v : Word) :
    Trace (atState 0 (copy v ++ w) p o) (copy v).length (atState 0 w p (v.reverse ++ o)) := by
  induction v generalizing o with
  | nil => exact Program.Path.refl _
  | cons b v ih =>
    have a := (copyBit (copy v ++ w) p o b).trans (ih (b::o))
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact a.mono (by simp [copy]; omega)

theorem save (b : Bool) : Trace (atState 0 (push b ++ w) p o) 3 (atState 0 w (b::p) o) := by
  have a : Trace (atState 0 (push b ++ w) p o) 1 (atState 2 (false::b::w) p o) :=
    .step (congrArg (State.mk 2) (by funext i; rcases i with _|(_|_) <;> rfl))
  have c : Trace (atState 2 (false::b::w) p o) 1 (atState 3 (b::w) p o) :=
    .step (congrArg (State.mk 3) (by funext i; rcases i with _|(_|_) <;> rfl))
  exact (a.trans c).trans (.step (congrArg (State.mk 0) (by funext i; rcases i with _|(_|_) <;> rfl)))

theorem leaf : Trace (atState 0 (close ++ w) p o) 2 (atState 4 w p o) := by
  have a : Trace (atState 0 (close ++ w) p o) 1 (atState 2 (true::w) p o) :=
    .step (congrArg (State.mk 2) (by funext i; rcases i with _|(_|_) <;> rfl))
  exact a.trans (.step (congrArg (State.mk 4) (by funext i; rcases i with _|(_|_) <;> rfl)))

theorem insert : Trace (atState 4 w (true::p) o) 4 (atState 4 w p (zeros ++ o)) := by
  have a : Trace (atState 4 w (true::p) o) 1 (atState 5 w p (false::o)) :=
    .step (congrArg (State.mk 5) (by funext i; rcases i with _|(_|_) <;> rfl))
  have b : Trace (atState 5 w p (false::o)) 1 (atState 6 w p (false::false::o)) :=
    .step (congrArg (State.mk 6) (by funext i; rcases i with _|(_|_) <;> rfl))
  have c : Trace (atState 6 w p (false::false::o)) 1 (atState 7 w p (false::false::false::o)) :=
    .step (congrArg (State.mk 7) (by funext i; rcases i with _|(_|_) <;> rfl))
  exact ((a.trans b).trans c).trans
    (.step (congrArg (State.mk 4) (by funext i; rcases i with _|(_|_) <;> rfl)))

theorem resume : Trace (atState 4 w (false::p) o) 1 (atState 0 w p o) :=
  .step (congrArg (State.mk 0) (by funext i; rcases i with _|(_|_) <;> rfl))

theorem stop : Trace (atState 4 [] [] o) 1 (atState 8 [] [] o) :=
  .step (congrArg (State.mk 8) (by funext i; rcases i with _|(_|_) <;> rfl))

end ATL.Complexity.LiteralMachine
