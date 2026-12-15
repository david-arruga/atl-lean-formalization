import ATL.Complexity.HitSchedule

/-! Experimental glue between two distinct local tape contracts. Lean code
places boundaries, collects the answers and builds each fresh row frame.
These operations are outside the measured machine calls. -/
open ATL.Complexity ATL.Encoding ATL.Complexity.DecisionLink
private def unary (n : Nat) := List.replicate n true ++ [false]
private def raw (n : Nat) := [n.testBit 1,n.testBit 0]
private def row (ds ts : List Nat) := [true] ++ ds.flatMap unary ++ ts.flatMap raw
private def testWord := unary 3 ++ unary 1 ++ unary 3 ++ raw 2 ++
  row [2,1,3] [2,1,2,0,1,0] ++ row [1,1,1] [1] ++ row [1,2,2] [2,2,1,0] ++
  [false,false,false,false]
private def run {a n : Nat} (M : Machine n a) (i : Int) (s : Tape a) (stop : Int)
    (cap : Nat) : IO Bool := do
  let mut c : Config n a := ⟨M.start,i,s⟩
  let mut t := 0
  let mut lo := i
  let mut hi := i
  while t < cap && (M.answer c.control).isNone do
    c := M.tick c
    lo := min lo c.head
    hi := max hi c.head
    t := t+1
  let some b := M.answer c.control | throw (IO.userError "timeout")
  unless c.head == stop do throw (IO.userError "head")
  for k in [:(hi-lo).toNat+1] do
    unless c.tape (lo+k) == s (lo+k) do throw (IO.userError "tape")
  return b
def main : IO Unit := do
  let some x := decodeGame testWord | throw (IO.userError "encoding")
  let mut n := 0
  let mut hits := 0
  let mut yes := 0
  for s in List.finRange x.states.val do
    for target in [:8] do
      let r : RegionPass.Report x.states.val :=
        ⟨Vector.ofFn fun i => target.testBit i.val,0,0⟩
      let mut stream := []
      for j in [:entries (x.rows s).menus] do
        let addr := HitSchedule.offset x s j
        let some (a,_) := readIndex x.states.val (testWord.drop addr) | throw (IO.userError "field")
        let tape := HitField.tape testWord r addr
        let i := HitField.top x.states.val
        let b ← run HitCall.machine i tape (i+a.val+1) (HitCall.cost addr a)
        stream := stream ++ [b]
        hits := hits+1
      unless stream == GameQuery.hits x s r do throw (IO.userError "stream")
      for mask in [:8] do
        let c := Vector.ofFn (n := x.players.val) (fun i => mask.testBit i.val)
        let menu := FrameLayout.menus (x.rows s).menus
        let tape := FrameLayout.input menu c.toList stream [] [] []
        let b ← run FrameQuery.machine menu.length tape menu.length 20000
        unless b == RegionPass.atS (RegionPass.next x c r) s do throw (IO.userError "predecessor")
        n := n+1
        if b then yes := yes+1
  IO.println s!"hits={hits} queries={n} yes={yes}"
