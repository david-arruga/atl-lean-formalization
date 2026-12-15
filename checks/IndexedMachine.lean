import ATL.Complexity.BooleanDecision
import ATL.Complexity.CounterCriterion

/-! Independent binary fixtures. Only the Boolean machine is timed.
Strategic experiments run the pure counter algorithm separately. -/
open ATL.Complexity ATL.Encoding

private def bits (s : String) := s.toList.map (· == '1')
private def word (n k : Nat) := (List.range n).reverse.map k.testBit
private def unary (n : Nat) := List.replicate n true ++ [false]

private def runWord (w : Word) (valid truth expected : Bool) : IO Nat := do
  unless GameScan.valid w == valid && modelCheck w == truth &&
      IndexedDecision.answer BooleanDecision.policy w == expected do
    throw (IO.userError s!"bad reference {w}")
  let m := BooleanDecision.machine
  let mut c := m.initial w
  let mut t := 0
  while t < 300000 && (m.answer c.control).isNone do
    c := m.tick c
    t := t+1
  unless m.answer c.control == some expected && t ≤ 300*(w.length+5)^6 do
    throw (IO.userError s!"wrong halt {t} on {w}")
  return t

private def booleanRows : IO Unit := do
  let mut total := 0
  let mut yes := 0
  let mut mx := 0
  for q in [1,2,3,4,5] do
    for p in [1,3,5] do
      let label := fun s a => (s+a)%3 == 0
      let row := fun s =>
        let count := s%3+1
        (List.range p).map (label s) ++ unary count ++
          (List.range count).flatMap (fun j => word (indexWidth q) ((s+j)%q))
      let rows := (List.range q).flatMap row
      let atom := fun a => bits "000" ++ word (indexWidth p) a
      for start in [:q] do
        let game := unary 1 ++ unary p ++ unary q ++ word (indexWidth q) start ++ rows
        let x := label start 0
        let y := label start (p-1)
        for (f,b) in [(atom 0,x),(bits "001" ++ atom (p-1),!y),
            (bits "010001" ++ atom 0 ++ atom (p-1),(!x || y)),
            (bits "001010" ++ atom (p-1) ++ bits "010" ++ atom 0 ++ atom (p-1),!(y || x || y))] do
          let t ← runWord (game ++ f) true b b
          if b then yes := yes+1
          total := total+1
          mx := max mx t
  IO.println s!"Boolean={total} yes={yes} no={total-yes} max={mx}"

private def rejection : IO Unit := do
  let game := bits "10101001100"
  let a := bits "0000"
  let w := game ++ bits "010001" ++ a ++ a
  let mut mx := 0
  for f in [bits "0110" ++ a,bits "1001" ++ a,bits "1010" ++ a ++ a,
      bits "010" ++ a ++ bits "0111" ++ a,bits "0101000" ++ a ++ a] do
    mx := max mx (← runWord (game ++ f) true true false)
  for n in [:w.length] do
    mx := max mx (← runWord (w.take n) false false false)
  for v in [w ++ [false],game ++ bits "110",game ++ bits "0001",
      bits "10101011100" ++ a,bits "10101001101" ++ a] do
    mx := max mx (← runWord v false false false)
  IO.println s!"true strategic=5 cuts={w.length} other malformed=5 max={mx}"

private def strategic : IO Unit := do
  let mut rows := 0
  let mut layers := 0
  let mut yes := 0
  for table in [:64] do
    let game := unary 3 ++ unary 1 ++ unary 2 ++ [false] ++
      [true] ++ unary 2 ++ unary 1 ++ unary 3 ++ word 6 table ++
      [false] ++ unary 1 ++ unary 2 ++ unary 1 ++ bits "10" ++ bits "0000"
    let some x := decodeGame game | throw (IO.userError "bad strategic fixture")
    unless CounterPairs.events x game.length == 40 do throw (IO.userError "pair count")
    for mask in [:8] do
      let c := Vector.ofFn (n := x.players.val) (fun i => mask.testBit i.val)
      for target in [:4] do
        let r : RegionPass.Report x.states.val :=
          ⟨Vector.ofFn fun i => target.testBit i.val,7,9⟩
        for s in List.finRange x.states.val do
          let (b,ds) := CounterSearch.test x game s c r
          unless b == RegionPass.atS (RegionPass.next x c r) s && ds == MenuLayout.fresh (x.rows s).menus do
            throw (IO.userError "two counters")
          if b then yes := yes+1
          rows := rows+1
        if table%9 == 0 then
          let t := RegionEval.neg r
          for i in [:4] do
            unless CounterRegions.safe x game c r.bits i == (RegionPass.safety x c r i).bits &&
                CounterRegions.untilBits x game c r.bits t.bits i == (RegionPass.reach x c r t i).bits do
              throw (IO.userError "temporal layers")
            layers := layers+1
  IO.println s!"predecessor={rows} yes={yes} no={rows-yes} G/U pairs={layers}"

def main : IO Unit := do
  rejection
  strategic
  booleanRows
