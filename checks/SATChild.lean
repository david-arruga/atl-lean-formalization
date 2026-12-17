import ATL.Complexity.SATChildClock

/-! Run actual transitions with a bounded array. Check both decision
and exact restoration, including the parent's pending output. -/
open ATL ATL.Encoding ATL.Complexity SATChildView SATChildQueries

private def bits (s : String) : Word := s.toList.map (· == '1')

private def run {n : Nat} (m : Machine n SATChildView.width)
    (start : Int) (input : DecisionLink.Tape SATChildView.width) (cap : Nat) (expected : Bool) : IO Nat := do
  let _ : Inhabited (Symbol SATChildView.width) := ⟨.blank⟩
  let initial := (Array.range 128).map fun j : Nat => input ((j : Int)-96)
  let mut cells := initial
  let mut q := m.start
  let mut i : Int := start
  let mut t := 0
  while t < cap && (m.answer q).isNone do
    unless -96 ≤ i && i < 32 do throw (IO.userError "outside array")
    let j := (i+96).toNat
    let cmd := m.transition q cells[j]!
    cells := cells.set! j cmd.write
    i := i+cmd.move.offset
    q := cmd.target
    t := t+1
  unless m.answer q == some expected && i == start && cells == initial do
    throw (IO.userError s!"decision or restoration failed at {t} of {cap}")
  return t

private def check (word : String) (full : Bool) : IO Unit := do
  let some x := SATInput.parse (bits word) | throw (IO.userError word)
  let b := word.length
  let ws := SATChoices.masks (SATTableCounter.dim x)
  let r := ws.length
  let cells := (Array.range 128).map fun j : Nat => SATReadRows.output x ((j : Int)-96)
  let base : SATCanvas.Base := fun i => cells[(i+96).toNat]?.getD .blank
  let vectors := if full then SATChoices.masks r else
    [List.replicate r false, List.replicate r true, (List.range r).map (fun i => i%3 == 1)]
  let masks := if full then ws else [ws.head!,ws[r/2]!,ws.getLast!]
  let cuts := if full then List.range (r+1) else [0,r/2,r]
  let f := fun a b : Bool => a != b
  let mut runs := 0
  let mut ticks := 0
  let mut yes := 0
  for v in vectors do
    let live := SATChoices.pick ws v
    for p in masks do
      let hit := live.any fun w => f (p.headD false) (w.headD false)
      for j in cuts do
        let d := (v.take j).map (!·)
        let ink := SATCanvas.paint base (-2) (b+2) p (SATSnapshot.bank v d)
        let painted := SATChildView.clean (SATCanvas.board base ink)
        let cached := (Array.range 128).map fun k : Nat => painted ((k : Int)-96)
        let a := fun i : Int => cached[(i+96).toNat]?.getD .blank
        let k ← run (SATChildAny.machine (rootQuery f)) (-3) a
          (SATBankRound.budget b r (2*(2*b+7))) hit
        let l ← run (SATChildAny.machine (DecisionSeq.stop SATChildView.width true)) (-3) a
          (SATBankRound.budget b r 0) (!live.isEmpty)
        ticks := ticks+k+l
        runs := runs+2
        if hit then yes := yes+1
        if !live.isEmpty then yes := yes+1
  IO.println s!"slots={r} runs={runs} true={yes} false={runs-yes} ticks={ticks}"

private def paired : IO Unit := do
  let some x := SATInput.parse (bits "10100000") | throw (IO.userError "parse")
  let b := (encodeFormula x).length
  let cells := (Array.range 128).map fun j : Nat => SATReadRows.output x ((j : Int)-96)
  let base : SATCanvas.Base := fun i => cells[(i+96).toNat]?.getD .blank
  let ws := SATChoices.masks (SATTableCounter.dim x)
  let v := [true,false,true,false]
  let make := fun w d => SATCanvas.board base
    (SATCanvas.paint base (-2) (b+2) w (SATSnapshot.bank v d))
  let mut runs := 0
  let mut ticks := 0
  let es := SATVirtual.entries x
  for p in ws do
    for w in ws do
      let a := pairTape (make p [false,true]) (make w [true])
      for e in es do
        let expected := (SATChildSearch.encode x p).contains (SATVirtual.key x e) &&
          !(SATChildSearch.encode x w).contains (SATVirtual.key x e)
        let k ← run (query e.kind (fun c d => c && !d)) e.addr a (2*(501*(b+5)^6)) expected
        ticks := ticks+k
        runs := runs+1
  IO.println s!"paired queries={runs} transitions={ticks}"

def main : IO Unit := do
  paired
  let a := "0000"
  check ("1010" ++ a) true
  check ("11010" ++ "01110" ++ a) false
  check ("1010" ++ "1001" ++ a) false
