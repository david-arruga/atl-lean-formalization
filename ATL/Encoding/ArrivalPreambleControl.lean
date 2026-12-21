import ATL.Encoding.ArrivalPilotHalt

/-! Complete the output prefix before the directory pass. The original
state width is consumed to initialize identity reference zero. The
target width is restored for processing every proposal. -/
namespace ATL.Encoding.Listed.Forward.Preamble
open Stack Op

inductive PC where
  | capacity | keys | flip | pad | restore | point | zero
  | next | write | carry | back | erase | done | fault
  deriving Repr, DecidableEq

def stopBit := { idle with out := push false }

def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .capacity,h =>
    if h.bits.isSome then (.capacity,{ idle with bits := pop, out := push true })
    else (.keys,stopBit)
  | .keys,h =>
    if h.menu.isSome then (.keys,{ idle with menu := pop, pending := push true, out := push true })
    else (.flip,stopBit)
  | .flip,h =>
    match h.left,h.hits with
    | none,_ => (.pad,idle)
    | some b,some _ => (.flip,{ idle with
        left := pop, right := push b, hits := pop, spent := push true })
    | _,_ => (.fault,idle)
  | .pad,h =>
    if h.hits.isSome then (.pad,{ stopBit with hits := pop, spent := push true })
    else (.restore,idle)
  | .restore,h =>
    if h.spent.isSome then (.restore,{ idle with spent := pop, hits := push true })
    else (.point,idle)
  | .point,h =>
    match h.right with
    | none => (.zero,idle)
    | some b => (.point,{ idle with right := pop, out := push b })
  | .zero,h =>
    if h.width.isSome then (.zero,{ idle with width := pop, action := push false })
    else (.next,idle)
  | .next,h =>
    if h.pending.isSome then (.write,{ idle with pending := pop }) else (.erase,idle)
  | .write,h =>
    match h.action with
    | none => (.carry,idle)
    | some b => (.write,{ idle with action := pop, usedAction := push b, out := push b })
  | .carry,h =>
    match h.usedAction with
    | none => (.next,{ idle with action := push true })
    | some false => (.back,{ idle with action := push true, usedAction := pop })
    | some true => (.carry,{ idle with action := push false, usedAction := pop })
  | .back,h =>
    match h.usedAction with
    | none => (.next,idle)
    | some b => (.back,{ idle with action := push b, usedAction := pop })
  | .erase,h =>
    if h.action.isSome then (.erase,{ idle with action := pop }) else (.done,idle)
  | .done,_ => (.done,idle)
  | .fault,_ => (.fault,idle)

def prog : Local.Program PC := ⟨rule,fun q => q == .done⟩

def st (q : PC) (l r o : Word) (u n k d w s : Nat) (a b : Word) : Local.State PC :=
  ⟨q,{ uniform [] with
    left := l, right := r, out := o, bits := unary u, menu := unary n,
    pending := unary k, width := unary d, hits := unary w, spent := unary s,
    action := a, usedAction := b }⟩

def boot (l o : Word) (u n d w : Nat) := st .capacity l [] o u n 0 d w 0 [] []

end ATL.Encoding.Listed.Forward.Preamble
