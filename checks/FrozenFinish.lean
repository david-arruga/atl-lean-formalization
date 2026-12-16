import ATL.Complexity.FrozenFinish

/-! Local, timed G and U calls on cycles with a possible self-loop.
The U harness supplies both aligned operands. The expected vectors use
only modular arithmetic on the fixture, independent of RegionPass. -/
open ATL.Complexity ATL.Encoding ATL.Complexity.DecisionLink

private def unary (n : Nat) := List.replicate n true ++ [false]
private def word (n k : Nat) := (List.range n).reverse.map k.testBit

private def run {n a : Nat} (M : Machine n a) (input expected : Tape a)
    (i : Nat) (answer : Bool) (bound lo hi : Nat) : IO (Nat × Tape a) := do
  let mut c : Config n a := ⟨M.start,i,input⟩
  let mut ticks := 0
  while ticks < bound && (M.answer c.control).isNone do
    c := M.tick c
    ticks := ticks+1
  unless M.answer c.control == some answer && c.head == i do
    throw (IO.userError s!"expected {answer} at {i}, got {M.answer c.control} at {c.head} after {ticks}")
  for k in [:lo+hi+1] do
    let j := (k : Int)-lo
    unless c.tape j == expected j do throw (IO.userError s!"changed cell {j} after {ticks}")
  return (ticks,c.tape)

def main : IO Unit := do
  let mut count := 0
  let mut peak := 0
  for q in [1,2,3] do
    let d := indexWidth q
    for branching in [false,true] do
      let rows := (List.range q).flatMap fun s =>
        let dest := if branching then [s,(s+1)%q] else [(s+1)%q]
        [s+1 == q] ++ unary dest.length ++ dest.flatMap (word d)
      let game := unary 1 ++ unary 1 ++ unary q ++ word d 0 ++ rows
      let atom := [false,false,false,false]
      for full in [false,true] do
        for safe in [false,true] do
          let w := game ++ word 3 (if safe then 4 else 5) ++ [full] ++ atom ++
            (if safe then [] else atom)
          let some x := decodeGame w | throw (IO.userError "bad fixture")
          let mk := fun f : Nat → Bool =>
            (⟨Vector.ofFn fun j => f j.val,0,0⟩ : RegionPass.Report x.states.val)
          let guard := mk fun j => j+1 != q
          let goal := mk fun j => j+1 == q
          let tail := if full then [goal] else []
          -- G can avoid the last state only by staying. U can be delayed
          -- forever outside the target only by an opposing self-loop.
          let result := mk fun j => if safe then j+1 != q && full && branching
            else j+1 == q || full || !branching
          let expected := FrozenTrack.base x (result :: tail)
          let i := game.length
          let lo := 3*(q+1)+7
          let hi := w.length+d+3
          let (ticks,_) ← if safe then
            run FrozenFinish.machine (FrozenTrack.base x (guard :: tail)) expected i true 200000 lo hi
          else
            let a := FrozenGate.store x tail FrozenTrack.empty guard goal 0
            run FrozenFinish.finish (TrackProduct.tape a (RegionSweep.layout x (goal :: tail)))
              expected i true 200000 lo hi
          unless ticks ≤ FrozenFinish.time w.length do throw (IO.userError "time")
          count := count+1
          peak := max peak ticks
  IO.println s!"local={count} peak={peak}"
