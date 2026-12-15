import ATL.Complexity.StreamTransfer

/-! Raw binary fixtures with independently placed pins, expected
output positions and truth bits. The final bridge uses the test harness. -/
open ATL.Complexity ATL.Encoding ATL.Complexity.DecisionLink ATL.Complexity.FieldCell

private def unary (n : Nat) := List.replicate n true ++ [false]
private def word (n k : Nat) := (List.range n).reverse.map k.testBit

private def run {n a : Nat} (M : Machine n a) (input : Tape a) (i j : Int)
    (answer : Bool) (bound : Nat) : IO (Nat × Tape a) := do
  let mut c : Config n a := ⟨M.start,i,input⟩
  let mut ticks := 0
  while ticks < bound && (M.answer c.control).isNone do
    c := M.tick c
    ticks := ticks+1
  unless M.answer c.control == some answer && c.head == j do
    throw (IO.userError s!"expected {answer} at {j}, got {M.answer c.control} at {c.head} after {ticks}")
  return (ticks,c.tape)

private def equal (s t : Tape 864) (lo hi : Int) : IO Unit := do
  for k in [:(hi-lo).toNat+1] do
    let j := lo+k
    unless s j == t j do throw (IO.userError s!"changed cell {j}")

private def fields : IO Unit := do
  let mut count := 0
  let mut mx := 0
  for q in [1,2,3,4,5,7,8,9,16,17] do
    let d := indexWidth q
    for i in List.finRange q do
      for b in [false,true] do
        for suffix in [[],[false],[true,false]] do
          let w := [b] ++ word d i.val ++ suffix
          let r : RegionPass.Report q :=
            ⟨Vector.ofFn fun a => if a == i then b else !b,0,0⟩
          let marks : Layer := fun j =>
            ⟨if j == 0 then .first else if j == 1 then .more else
              if j == d+1 then .last else .plain, some (j == 0),none⟩
          let s := FieldPlan.base w r marks
          let (t,v) ← run SuccessorStep.machine s 1 (d+1 : Nat) b 50000
          unless t == SuccessorStep.time 1 i do throw (IO.userError "step cost")
          equal s v (-(q : Int)-2) (w.length+2 : Nat)
          count := count+1
          mx := max mx t
  IO.println s!"fields={count} max={mx}"

private def streams : IO Unit := do
  let mut count := 0
  let mut total := 0
  let mut queries := 0
  let mut yes := 0
  let mut mx := 0
  for q in [1,2,3,4,5,8,9] do
    let d := indexWidth q
    let head := unary 2 ++ unary 1 ++ unary q
    let first := head.length+d
    let menus := fun s => [(s%2)+1,if s%3 == 0 then 3 else 1]
    let dest := fun s => (List.range ((menus s).prod)).map fun n => (s+n/2)%q
    let directory := fun s => [s%2 == 0] ++ (menus s).flatMap unary
    let rows := (List.range q).map fun s => directory s ++ (dest s).flatMap (word d)
    let w := head ++ word d (q-1) ++ rows.flatten ++ [false,false,false,false]
    let some x := decodeGame w | throw (IO.userError "unexpected malformed fixture")
    for s in List.finRange x.states.val do
      let start := first+(rows.take s.val).flatten.length+(directory s.val).length
      let stop := start+(dest s.val).length*d
      for pattern in [:4] do
        let label := fun i : Nat => if pattern == 0 then false else
          if pattern == 1 then true else i%2 == pattern-2
        let r : RegionPass.Report x.states.val := ⟨Vector.ofFn fun i => label i.val,7,11⟩
        let bs := (dest s.val).map label
        let tags := fun j : Int => if j == start then Tag.first else
          if j == stop then Tag.last else Tag.plain
        let source := HitField.source w r
        let a : Layer := fun j => ⟨tags j,if j == stop then some true else none,
          if j == head.length then some false else if j == first then some true else none⟩
        let z : Layer := fun j => ⟨tags j,if j < start then none else bs[(j-start).toNat]?,none⟩
        let (t,v) ← run SuccessorStream.machine (tape a source) first start true 500000
        equal v (tape z source) (-(q : Int)-2) (w.length+d+2 : Nat)
        let hits := (StreamTransfer.extract v start bs.length).filterMap id
        unless hits == bs && t ≤ 21*(w.length+2)^3 do throw (IO.userError "stream")
        mx := max mx t
        count := count+1
        total := total+hits.length
        for mask in [:4] do
          let c := Vector.ofFn (n := x.players.val) (fun i => mask.testBit i.val)
          let menu := (menus s.val).flatMap unary
          let framed := FrameLayout.input menu c.toList hits [] [] []
          let truth := RegionPass.atS (RegionPass.next x c r) s
          let _ ← run FrameQuery.machine framed menu.length menu.length truth 30000
          if truth then yes := yes+1
          queries := queries+1
  IO.println s!"streams={count} hits={total} max={mx} queries={queries} yes={yes}"

def main : IO Unit := do
  fields
  streams
