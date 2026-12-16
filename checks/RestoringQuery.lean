import ATL.Complexity.RowTraversal

/-! The harness sequences the component calls. It passes the returned
tape directly to the next control and checks every observed configuration
at call boundaries against independent row addresses and truth values. -/
open ATL.Complexity ATL.Encoding ATL.Complexity.DecisionLink

example : Machine 582 56214441 := RestoringQuery.machine
example : Machine 14 18738144 := ReportShuttle.machine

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
  let mut rowsSeen := 0
  let mut accepted := 0
  let mut trips := 0
  let mut maxTicks := 0
  let mut over := 0
  for (q,k,p) in [(1,1,1),(2,2,2),(3,2,1),(5,1,3),(6,2,2)] do
    let d := indexWidth q
    let header := unary k ++ unary p ++ unary q ++ word d 0
    let menus := fun s : Nat => if k == 1 then [1] else [s%2+1,2]
    let dest := fun s => (List.range (menus s).prod).map fun n => (s+n/2)%q
    let rows := (List.range q).map fun s => List.replicate p (s%2 == 0) ++
      (menus s).flatMap unary ++ (dest s).flatMap (word d)
    let game := header ++ rows.flatten
    let atom := [false,false,false] ++ word (indexWidth p) 0
    for op in [3,4,5] do
      let pre := if op == 4 then [false,false,true] else []
      let i := game.length+pre.length
      for variant in [:4] do
        let bits := (List.range k).map variant.testBit
        let w := game ++ pre ++ word 3 op ++ bits ++ atom ++ (if op == 5 then atom else [])
        let some x := decodeGame w | throw (IO.userError "bad game")
        let c := Vector.ofFn (n := x.players.val) (fun j => variant.testBit j.val)
        let r : RegionPass.Report x.states.val :=
          ⟨Vector.ofFn fun j => if variant == 0 then false else
            if variant == 3 then true else j.val%2 == variant-1,4,9⟩
        let other : RegionPass.Report x.states.val := ⟨r.bits.map (!·),0,0⟩
        let tail := if variant == 0 then [] else if variant == 1 then [r] else
          if op == 3 then [other] else [other,r]
        let stack := r :: tail
        let size := stack.length*(q+1)
        let lo := size+6
        let hi := w.length+d+3
        let base := RowSelect.clean x stack
        let mut v := base
        for s in (List.finRange x.states.val).reverse do
          let j := header.length+(rows.take s.val).flatten.length
          let selected := fun t : Int => if t == j then
            TrackProduct.pack (.blank : Symbol 0) (ReturnPins.mark (WorkReset.clean x stack t))
            else base t
          let (nav,u) ← run (RowSelect.machine (s.val+1 == q)) v selected i true 10000 lo hi
          unless nav == 2*(i-j)+1 do throw (IO.userError "wrong navigation time")
          let expected := RegionPass.atS (RegionPass.next x c r) s
          let (time,out) ← run RestoringQuery.machine u selected i expected 100000 lo hi
          unless time ≤ 63*(w.length+2)^3 do throw (IO.userError "query cost")
          v := out
          if expected then accepted := accepted+1
          maxTicks := max maxTicks time
          rowsSeen := rowsSeen+1
          let (t,_) ← run ReportShuttle.machine (StackReport.input x s r tail)
            (StagedPredecessor.input x s r stack) i true 100000 lo hi
          unless t+q*q == 2*i+2*size+q+11+2*(size+3)*q do
            throw (IO.userError "wrong report time")
          if size+3 < 2*q then over := over+1
        let (last,_) ← run (RowSelect.machine false) v base i false 10000 lo hi
        unless last == 2*i+7 do throw (IO.userError "wrong final navigation time")
        trips := trips+1
  IO.println s!"traversals={trips} rows={rowsSeen} yes={accepted} overlap={over} max={maxTicks}"
