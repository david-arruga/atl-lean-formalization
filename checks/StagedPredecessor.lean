import ATL.Complexity.StagedPredecessor

/-! Run the composed machine with no intervention between phases.
The fixture computes coordinates and expected truth independently of the
transport implementation. Compare every symbol in the inspected span. -/
open ATL.Complexity ATL.Encoding ATL.Complexity.DecisionLink
  ATL.Complexity.TrackProduct ATL.Complexity.FieldCell

example : Machine 477 18738144 := StagedPredecessor.machine

private def unary (n : Nat) := List.replicate n true ++ [false]
private def word (n k : Nat) := (List.range n).reverse.map k.testBit

private def run {n a : Nat} (M : Machine n a) (input output : Tape a) (i j : Int)
    (answer : Bool) (bound : Nat) (lo hi : Int) : IO Nat := do
  let mut c : Config n a := ⟨M.start,i,input⟩
  let mut ticks := 0
  while ticks < bound && (M.answer c.control).isNone do
    c := M.tick c
    ticks := ticks+1
  unless M.answer c.control == some answer && c.head == j do
    throw (IO.userError s!"expected {answer} at {j}, got {M.answer c.control} at {c.head} after {ticks}")
  for k in [:(hi-lo).toNat+1] do
    let pos := lo+k
    unless c.tape pos == output pos do throw (IO.userError s!"unexpected final cell {pos}")
  return ticks

def main : IO Unit := do
  let mut count := 0
  let mut yes := 0
  let mut mx := 0
  let mut overlap := 0
  let mut differing := 0
  for (q,k) in [(1,1),(2,2),(3,2),(5,2),(1,8),(2,8)] do
    let d := indexWidth q
    let head := unary k ++ unary 1 ++ unary q
    let first := head.length+d
    let menus := fun s : Nat => if k == 2 then [2,2+s%2] else List.replicate k 1
    let dest := fun s => (List.range ((menus s).prod)).map fun n => (s+n/(2+s%2))%q
    let directory := fun s => [s%2 == 0] ++ (menus s).flatMap unary
    let rows := (List.range q).map fun s => directory s ++ (dest s).flatMap (word d)
    let game := head ++ word d (q-1) ++ rows.flatten
    let atom := [false,false,false,false]
    for op in [3,4,5] do
      let pre := if op == 4 then [false,false,true] else []
      let i := game.length+pre.length
      for mask in [0,1,2,2^k-1] do
        let bits := (List.range k).map mask.testBit
        let w := game ++ pre ++ word 3 op ++ bits ++ atom ++ (if op == 5 then atom else [])
        let some x := decodeGame w | throw (IO.userError "malformed fixture")
        for s in List.finRange x.states.val do
          let guardPos := first+(rows.take s.val).flatten.length
          let start := guardPos+(directory s.val).length
          let stop := start+(dest s.val).length*d
          for pattern in [:4] do
            let label := fun a : Nat => if pattern == 0 then false else
              if pattern == 1 then true else a%2 == pattern-2
            let r : RegionPass.Report x.states.val := ⟨Vector.ofFn fun a => label a.val,7,11⟩
            let other : RegionPass.Report x.states.val := ⟨Vector.replicate _ true,0,0⟩
            let st := if op == 5 then [r,other] else [r]
            let tags := fun j : Int => if j == start then Tag.first else
              if j == stop then Tag.last else Tag.plain
            let src := HitField.source w r
            let a : Layer := fun j => ⟨tags j,if j == stop then some true else none,
              if j == head.length then some false else if j == first then some true else none⟩
            let z : Layer := fun j => ⟨tags j,none,none⟩
            let markers : Tape 3 := fun j => if j == guardPos then .work 1 else
              if j == start then .work 2 else .blank
            let wrap := fun v : Tape 864 => TrackProduct.tape (IndexedAtom.layoutAt x st)
              (TrackProduct.tape (TrackProduct.tape v markers) QueryTransport.blank)
            let input := wrap (FieldCell.tape a (fun j => if j < 0 then src j else .blank))
            let output := wrap (FieldCell.tape z src)
            let c := Vector.ofFn (n := x.players.val) (fun j => mask.testBit j.val)
            let truth := RegionPass.atS (RegionPass.next x c r) s
            let rev := Vector.ofFn (n := x.players.val) (fun j => mask.testBit (k-1-j.val))
            if truth != RegionPass.atS (RegionPass.next x rev r) s then differing := differing+1
            if start+k ≥ i+3 then overlap := overlap+1
            let ticks ← run StagedPredecessor.machine input output i start truth 100000
              (-(3*(q : Int)+8)) (w.length+d+2 : Nat)
            unless ticks ≤ 49*(w.length+2)^3 do throw (IO.userError "cost")
            mx := max mx ticks
            count := count+1
            if truth then yes := yes+1
  IO.println s!"calls={count} yes={yes} max={mx} overlap={overlap} asymmetric={differing}"
