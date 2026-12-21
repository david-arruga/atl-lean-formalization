import ATL.Encoding.ArrivalCensusTranslation

/-! One binary counter for both widths and the padded start address.
Width calls skip the first unary mark. The address call starts at zero
with the target width and processes every mark. -/
namespace ATL.Encoding.Listed.Forward.Gauge
open Stack Op

inductive Job where
  | source | target | address
  deriving Repr, DecidableEq

inductive PC where
  | skip | loop | reverse | carry | back | restore | first | emit | done | fault
  deriving Repr, DecidableEq

def mark (j : Job) (a : Op) : Bank Op :=
  { idle with action := a, width := push true, dst := if j == .target then push false else keep }

def consume := { idle with menu := pop, pending := push true }

def rule (j : Job) : PC → Bank (Option Bool) → PC × Bank Op
  | .skip,h => if h.menu.isSome then (.loop,consume) else (.fault,idle)
  | .loop,h => if h.menu.isSome then (.reverse,consume) else (.restore,idle)
  | .reverse,h =>
    match h.action with
    | none => (.carry,idle)
    | some b => (.reverse,{ idle with action := pop, usedAction := push b })
  | .carry,h =>
    match h.usedAction with
    | none => (.loop,{ idle with action := push true })
    | some false => (.back,{ idle with action := push true, usedAction := pop })
    | some true => (.carry,{ idle with action := push false, usedAction := pop })
  | .back,h =>
    match h.usedAction with
    | none => (.loop,idle)
    | some b => (.back,{ idle with action := push b, usedAction := pop })
  | .restore,h =>
    if h.pending.isSome then (.restore,{ idle with pending := pop, menu := push true })
    else if j == .address then (.done,idle) else (.first,idle)
  | .first,h =>
    if h.action.isSome then (.emit,idle) else (.emit,mark j keep)
  | .emit,h =>
    if h.action.isSome then (.emit,mark j pop) else (.done,idle)
  | .done,_ => (.done,idle)
  | .fault,_ => (.fault,idle)

def prog (j : Job) : Local.Program PC := ⟨rule j,fun q => q == .done⟩

/-- All other registers are parameters. In particular the row input
and the player and label counters are never read by this rule. -/
def st (f : Bank Word) (q : PC) (n s : Nat) (a b : Word) (d : Nat) (z : Word) : Local.State PC :=
  ⟨q,{ f with
    menu := unary n, pending := unary s, action := a, usedAction := b,
    width := unary d, dst := z }⟩

def ready (f : Bank Word) (n s : Nat) (a : Word) := st f .loop n s a [] 0 []

end ATL.Encoding.Listed.Forward.Gauge
