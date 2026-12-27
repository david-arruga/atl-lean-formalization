import ATL.Complexity.ATSWitness

/-! A finite-control witness adapter. The query supplies both the
raw length for the power generator and the reversed bytes for the
final pair. The stack holding its unary bound is consumed while
reading the witness header. -/
namespace ATL.Complexity.ATSOracleTape.Witness
open Encoding ATSStack

inductive Aux where
  | query | rev | marks | cert | count | tmp | result
  deriving DecidableEq

inductive Phase where
  | load | header | take | flip | prepend | mark | done | bad
  deriving DecidableEq

instance : Listing Aux where
  data := [.query,.rev,.marks,.cert,.count,.tmp,.result]
  mem i := by cases i <;> simp

instance : Listing Phase where
  data := [.load,.header,.take,.flip,.prepend,.mark,.done,.bad]
  mem i := by cases i <;> simp

abbrev Track := Raw.Track ⊕ Aux
abbrev Control (k : Nat) := Phase ⊕ Raw.Control (k-1)
abbrev Node (k : Nat) := ATSStack.State (Control k) Track Bool

def out : Track := .inr .result

def source : Track → Option Bool
  | .inl .word | .inr .query => some false
  | .inr .cert => some true
  | _ => none

def ops (b : Edits Aux Bool := fun _ => .stay)
    (a : Edits Raw.Track Bool := fun _ => .stay) : Edits Track Bool := Sum.elim a b

def command (k : Nat) (p : Phase) (c : Column Track Bool) : Control k × Edits Track Bool :=
  let go (q : Phase) (e : Edits Track Bool := ops) := (Sum.inl q,e)
  match p with
  | .load =>
    match c (.inr .query) with
    | none => (.inr (Setup.one k).start,ops)
    | some b => go .load (ops
      (fun | .query => .pop | .rev => .push b | .marks => .push true | _ => .stay)
      (fun | .base => .push true | _ => .stay))
  | .header =>
    match c (.inr .cert) with
    | none => go .bad
    | some false => go .take (ops fun | .cert => .pop | _ => .stay)
    | some true =>
      match c (.inl .right) with
      | none => go .bad
      | some _ => go .header (ops
        (fun | .cert => .pop | .count => .push true | _ => .stay)
        (fun | .right => .pop | _ => .stay))
  | .take =>
    match c (.inr .count),c (.inr .cert) with
    | none,_ => go .flip
    | some _,none => go .bad
    | some _,some b => go .take (ops fun
      | .count | .cert => .pop | .tmp => .push b | _ => .stay)
  | .flip =>
    match c (.inr .tmp) with
    | none => go .prepend
    | some b => go .flip (ops fun | .tmp => .pop | .result => .push b | _ => .stay)
  | .prepend =>
    match c (.inr .rev) with
    | none => go .mark (ops fun | .result => .push false | _ => .stay)
    | some b => go .prepend (ops fun | .rev => .pop | .result => .push b | _ => .stay)
  | .mark =>
    match c (.inr .marks) with
    | none => go .done
    | some _ => go .mark (ops fun | .marks => .pop | .result => .push true | _ => .stay)
  | .done | .bad => go p

def program (k : Nat) : Program (Control k) Track Bool where
  start := .inl .load
  answer q := match q with
    | .inl .done => some true
    | .inl .bad => some false
    | _ => none
  instruction q c := match q with
    | .inl p => command k p c
    | .inr u =>
      match (Setup.one k).answer u with
      | some b => (.inl (if b then .header else .bad),ops)
      | none =>
        let e := (Setup.one k).instruction u fun i => c (.inl i)
        (.inr e.1,ops (a:=e.2))
  input := fun _ => none

def entry (k : Nat) (q z : Word) : Node k :=
  ⟨(program k).start,fun j => match source j with
    | none => []
    | some false => q
    | some true => z⟩

end ATL.Complexity.ATSOracleTape.Witness
