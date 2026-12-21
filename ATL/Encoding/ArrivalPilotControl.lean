import ATL.Encoding.ArrivalPrimeWriter

/-! Load the original header directly from the validated word. Keep the
first two output fields together, duplicate q and retain a second copy
of its width for the identity references. -/
namespace ATL.Encoding.Listed.Forward.Pilot
open Stack Op

inductive PC where
  | players | atoms | states | width (q : Gauge.PC) | point | restore | done | fault
  deriving Repr, DecidableEq

def rule : PC → Bank (Option Bool) → PC × Bank Op
  | .players,h =>
    match h.right with
    | some true => (.players,{ idle with player := push true, out := push true, right := pop })
    | some false => (.atoms,{ idle with out := push false, right := pop })
    | none => (.fault,idle)
  | .atoms,h =>
    match h.right with
    | some true => (.atoms,{ idle with usedPlayer := push true, out := push true, right := pop })
    | some false => (.states,{ idle with out := push false, right := pop })
    | none => (.fault,idle)
  | .states,h =>
    match h.right with
    | some true => (.states,{ idle with menu := push true, bits := push true, right := pop })
    | some false => (.width .skip,{ idle with right := pop })
    | none => (.fault,idle)
  | .width q,h =>
    if (Gauge.prog .source).final q then (.point,idle) else
      let z := Gauge.rule .source q h
      (.width z.1,z.2)
  | .point,h =>
    match h.width,h.right with
    | none,_ => (.restore,idle)
    | some _,some b =>
      (.point,{ advance b with width := pop, spent := push true, dst := push true })
    | _,_ => (.fault,idle)
  | .restore,h =>
    if h.spent.isSome then (.restore,{ idle with width := push true, spent := pop })
    else (.done,idle)
  | .done,_ => (.done,idle)
  | .fault,_ => (.fault,idle)

def prog : Local.Program PC := ⟨rule,fun q => q == .done⟩

def st (q : PC) (i l o : Word) (k p n d b a : Nat) : Local.State PC :=
  ⟨q,{ uniform [] with
    right := i, left := l, out := o, player := unary k, usedPlayer := unary p,
    bits := unary n, menu := unary n, width := unary d, spent := unary b, dst := unary a }⟩

def boot (w : Word) := st .players w [] [] 0 0 0 0 0 0

def gauge (x : Local.State Gauge.PC) : Local.State PC := ⟨.width x.pc,x.data⟩

theorem gauge_step (x : Local.State Gauge.PC) (h : (Gauge.prog .source).final x.pc = false) :
    Local.step prog (gauge x) = gauge (Local.step (Gauge.prog .source) x) := by
  simp only [Local.step,gauge,prog,rule,h,Bool.false_eq_true,if_false]
  rfl

end ATL.Encoding.Listed.Forward.Pilot
