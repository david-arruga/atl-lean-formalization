import ATL.Encoding.ArrivalFeedTranslation

/-! Count the complete profiles of validated rows. Each consumed bit
moves to a history stack. A destination counts once irrespective of its
value or the number of copies of that value. -/
namespace ATL.Encoding.Listed.Forward.Census
open Stack Op

inductive PC where
  | next | labels | mask | menu (q : Feed.PC)
  | dest | take | restore | rewind | rows | done | fault
  deriving Repr, DecidableEq

/-- Reuse the menu multiplier. Its product starts at one, so it counts
profiles instead of bits. The fixed wiring sends menu bits to history. -/
def wire (h : Bank (Option Bool)) : Feed.Aux (Option Bool) :=
  ⟨h.right,none,none,none,h.player,none,h.spent,h.action,h.usedAction,h.size⟩

def menu (q : Feed.PC) (h : Bank (Option Bool)) : PC × Bank Op :=
  let z := Feed.rule q (wire h) (RowMachine.map (fun _ => none) RowMachine.waitOp)
  let a := z.2.1
  (.menu z.1,{ idle with
    right := a.input, left := z.2.2.core.menu, player := a.agents, spent := a.used,
    action := a.product, usedAction := a.temp, size := a.acc })

def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .next,h =>
    if h.menu.isSome then
      (.labels,{ idle with menu := pop, pending := push true, bits := push true })
    else (.rewind,idle)
  | .labels,h =>
    match h.usedPlayer,h.right with
    | none,_ => (.mask,idle)
    | some _,some b => (.labels,{ advance b with usedPlayer := pop, spent := push true })
    | _,_ => (.fault,idle)
  | .mask,h =>
    if h.spent.isSome then (.mask,{ idle with spent := pop, usedPlayer := push true })
    else (.menu .player,{ idle with action := push true })
  | .menu .dest,_ => (.dest,idle)
  | .menu q,h => menu q h
  | .dest,h =>
    if h.action.isSome then (.take,{ idle with action := pop }) else (.next,idle)
  | .take,h =>
    match h.width,h.right with
    | none,_ => (.restore,{ idle with bits := push true })
    | some _,some b => (.take,{ advance b with width := pop, spent := push true })
    | _,_ => (.fault,idle)
  | .restore,h =>
    if h.spent.isSome then (.restore,{ idle with spent := pop, width := push true })
    else (.dest,idle)
  | .rewind,h =>
    match h.left with
    | none => (.rows,idle)
    | some b => (.rewind,{ idle with left := pop, right := push b })
  | .rows,h =>
    if h.pending.isSome then (.rows,{ idle with pending := pop, menu := push true })
    else (.done,idle)
  | .done,_ => (.done,idle)
  | .fault,_ => (.fault,idle)

def prog : Local.Program PC := ⟨rule,fun q => q == .done⟩

def st (q : PC) (i s : Word) (n r p k d b m t a v : Nat) : Local.State PC :=
  ⟨q,{ uniform [] with
    right := i, left := s, menu := unary n, pending := unary r,
    usedPlayer := unary p, player := unary k, width := unary d, spent := unary b,
    action := unary m, usedAction := unary t, size := unary a, bits := unary v }⟩

def boundary (i s : Word) (n r p k d v : Nat) := st .next i s n r p k d 0 0 0 0 v

def boot (i : Word) (p k q d : Nat) := boundary i [] q 0 p k d 0

end ATL.Encoding.Listed.Forward.Census
