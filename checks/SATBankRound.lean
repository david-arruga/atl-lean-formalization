import ATL.Complexity.SATLiveChecks

/-! Run the finite transition functions on a checked array. Compare the
physical output cell by cell, including temporary space and the end blank.
Constant row tests isolate the round controller. The real root test runs on the reference survivor vector. -/
open ATL ATL.Encoding ATL.Complexity

private def bits (s : String) : Word := s.toList.map (· == '1')

private def run {n a : Nat} (m : Machine n a) (start : Int) (input : DecisionLink.Tape a)
    (limit : Nat) (ok : Bool) (finish : Option Int) (expected : DecisionLink.Tape a) : IO Nat := do
  let _ : Inhabited (Symbol a) := ⟨.blank⟩
  let mut q := m.start
  let mut i := start
  let mut t := 0
  let mut cells := (Array.range 256).map fun j : Nat => input ((j : Int)-128)
  while t < limit && (m.answer q).isNone do
    unless -128 ≤ i && i < 128 do throw (IO.userError "outside fixture array")
    let j := (i+128).toNat
    let cmd := m.transition q cells[j]!
    cells := cells.set! j cmd.write
    i := i+cmd.move.offset
    q := cmd.target
    t := t+1
  unless m.answer q == some ok do throw (IO.userError s!"decision after {t} ticks")
  if let some target := finish then
    unless i == target do throw (IO.userError s!"cursor {i}, expected {target}")
    for j in [:256] do
      unless cells[j]! == expected ((j : Int)-128) do
        throw (IO.userError s!"wrong cell {(j : Int)-128}")
  return t

open SATBankRound

/-- Cache the compiled table once per fixture. Zero membership bits
are blank, so only the negative vector cells vary between runs. -/
private def cached (x : FormulaInput) : Array (Symbol SATStamp.size) :=
  (Array.range 256).map fun j : Nat => SATReadRows.output x ((j : Int)-128)

private def withBits (cells : Array (Symbol SATStamp.size)) (v : Word) : DecisionLink.Tape SATCanvas.space :=
  let base : SATCanvas.Base := fun i => cells[(i+128).toNat]?.getD .blank
  SATCanvas.board base (SATTypeBits.bits v)

private def exercise (board : Word → DecisionLink.Tape SATCanvas.space)
    (v : Word) : IO Unit := do
  let input := board v
  let gone := List.replicate v.length false
  let keep := DecisionSeq.stop SATCanvas.space true
  let dropAll := DecisionSeq.stop SATCanvas.space false
  let _ ← run (SATBankRound.machine keep) (-3) input 100000 false (some (-3)) input
  let _ ← run (SATBankRound.machine dropAll) (-3) input 100000 (v != gone)
    (some (-3)) (board gone)
  let _ ← run (SATBankLoop.machine dropAll) (-3) input 200000 true
    (some (-3)) (board gone)
  let _ ← run SATPruneMachine.accept (-3) input 100000 (v[2]! || v[3]!)
    (some (-3)) (board (v.take 2 ++ [false,false]))
  let out := SATScatter.scatter v [false,true,false,true]
  for j in [:v.length+1] do
    let d := out.take j
    for i in [:v.length] do
      unless SATSnapshot.old (SATSnapshot.bank v d (SATTypeBits.cell i)) == v[i]! do
        throw (IO.userError "old vector lost")

private def check (text : String) (truth : Bool) : IO Unit := do
  let some x := SATInput.parse (bits text) | throw (IO.userError "fixture")
  let domain := TypeElimination.closure x.tree
  let ws := SATChoices.masks domain.length
  let candidates := subsets domain
  let labels := TypeElimination.types x.tree
  let v := candidates.map fun r => labels.contains r
  let rows := fun vec => SATChoices.pick candidates vec
  let step := fun vec => SATScatter.scatter vec (SATLive.decisions x (rows vec))
  let mut z := v
  for _ in [:v.length] do
    let d := step z
    unless rows d == TypeElimination.prune x.tree (rows z) do
      throw (IO.userError "round mismatch")
    if d == z then break
    z := d
  unless rows z == TypeElimination.survivors x.tree && x.sat == truth do
    throw (IO.userError "incorrect elimination")
  let cells := cached x
  let board := withBits cells
  let ticks ← run SATPruneMachine.accept (-3) (board z) 1000000 truth (some (-3))
    (board (SATRootSlot.clear z ws))
  IO.println s!"slots={v.length} live={v.count true} survivors={z.count true} answer={truth} ticks={ticks}"

def main : IO Unit := do
  let a := "0000"
  let h := "1010"
  let some x := SATInput.parse (bits (h ++ a)) | throw (IO.userError "atom")
  let cells := cached x
  let board := withBits cells
  for v in SATChoices.masks 4 do exercise board v
  IO.println "vectors=16 controller runs=64"
  check (h ++ a) true
  let taut := "010" ++ a ++ "001" ++ a
  check (h ++ "001" ++ taut) false
  check (h ++ "0010111" ++ taut) false
  check (h ++ "1001" ++ a) true
  check (h ++ "1011" ++ a ++ a) true
