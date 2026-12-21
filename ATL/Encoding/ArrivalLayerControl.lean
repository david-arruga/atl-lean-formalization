import ATL.Encoding.ArrivalLocalController

/-! Unary profile generation. Reverse the dense menu once. Each player
extends the current suffixes in ascending action order. Records are
length-prefixed payloads without tags. -/
namespace ATL.Encoding.Listed.Forward.Layer
open Stack Op

inductive PC where
  | flip | next | choose | record | grow | length | code | payload
  | rewind | clear | erase | swap | done | fault
  deriving Repr, DecidableEq

def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .flip,h =>
    match h.pending with
    | some b => (.flip,{ idle with pending := pop, menu := push b })
    | none => (.next,{ idle with right := push false })
  | .next,h =>
    match h.menu with
    | none => (.done,idle)
    | some false => (.choose,{ idle with menu := pop })
    | some true => (.fault,idle)
  | .choose,h =>
    match h.menu with
    | some true => (.record,{ idle with menu := pop })
    | _ => (.clear,idle)
  | .record,h =>
    match h.right with
    | none => (.rewind,idle)
    | some _ => (.grow,idle)
  | .grow,h =>
    match h.action with
    | some _ => (.grow,{ idle with action := pop, usedAction := push true, out := push true })
    | none => (.length,{ idle with out := push true })
  | .length,h =>
    match h.right with
    | some true => (.length,{ advance true with size := push true, out := push true })
    | some false => (.code,{ advance false with out := push false })
    | none => (.fault,idle)
  | .code,h =>
    match h.usedAction with
    | some _ => (.code,{ idle with action := push true, usedAction := pop, out := push true })
    | none => (.payload,{ idle with out := push false })
  | .payload,h =>
    match h.size,h.right with
    | none,_ => (.record,idle)
    | some _,some b => (.payload,{ advance b with size := pop, out := push b })
    | _,_ => (.fault,idle)
  | .rewind,h =>
    match h.left with
    | some b => (.rewind,{ idle with left := pop, right := push b })
    | none => (.choose,{ idle with action := push true })
  | .clear,h =>
    match h.action with
    | some _ => (.clear,{ idle with action := pop })
    | none => (.erase,idle)
  | .erase,h =>
    match h.right with
    | some _ => (.erase,{ idle with right := pop })
    | none => (.swap,idle)
  | .swap,h =>
    match h.out with
    | some b => (.swap,{ idle with out := pop, right := push b })
    | none => (.next,idle)
  | .done,_ => (.done,idle)
  | .fault,_ => (.fault,idle)

def prog : Local.Program PC := ⟨rule,fun q => q == .done⟩
abbrev State := Local.State PC

def st (pc : PC) (s l r o : Word) (a i n : Nat) : State :=
  ⟨pc,{ uniform [] with
    menu := s, left := l, right := r, out := o,
    action := unary a, usedAction := unary i, size := unary n }⟩

def boot (s : Word) : State := ⟨.flip,{ uniform [] with pending := s }⟩

def chunk (p : Word) := putHeader p.length p
def stream (ps : List Word) := ps.flatMap chunk

end ATL.Encoding.Listed.Forward.Layer
