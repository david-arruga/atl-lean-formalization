import ATL.Complexity.HitSchedule

/-! Local tape diagnostics. The independent enumeration uses lists of
actions in player order. No decoded-game oracle supplies the answer. -/
open ATL.Complexity ATL.Encoding ATL.Complexity.DecisionLink

private def check {n a : Nat} (M : Machine n a) (s : Tape a) (i j : Int)
    (answer : Bool) (bound : Nat) (exactTime := false) : IO Nat := do
  let mut c : Config n a := ⟨M.start,i,s⟩
  let mut ticks := 0
  let mut lo := i
  let mut hi := i
  while ticks < bound && (M.answer c.control).isNone do
    c := M.tick c
    ticks := ticks+1
    lo := min lo c.head
    hi := max hi c.head
  unless M.answer c.control == some answer && c.head == j && (!exactTime || bound == ticks) do
    throw (IO.userError s!"expected {answer} at {j}, got {M.answer c.control} at {c.head} after {ticks}")
  for k in [:(hi-lo).toNat+1] do
    unless c.tape (lo+k) == s (lo+k) do throw (IO.userError s!"changed cell {lo+k}")
  return ticks

private def profiles : List Nat → List (List Nat)
  | [] => [[]]
  | d :: ds => (List.range d).flatMap fun a => (profiles ds).map (a :: ·)

private def agrees (mask : Word) (x y : List Nat) :=
  (mask.zip (x.zip y)).all fun (b,i,j) => !b || i == j

private def wins (mask : Word) (ps : List (List Nat)) (hits : Word) :=
  ps.any fun x => (ps.zip hits).all fun (y,t) => !agrees mask x y || t

private def bits (n b : Nat) := (List.range n).map b.testBit

private def encoded (shape xs : List Nat) : WidthControl.Strip :=
  (shape.zip xs).flatMap fun (d,x) => List.replicate (d-x) (.input true) ++
    List.replicate x (.work 0) ++ [.input false]

private def compareTape (shape : List Nat) (mask : Word) (x y : List Nat) :=
  let frame := fun p => TapeView.tape ([.input true,MenuCarry.guardCell] ++
    encoded shape p ++ [MenuCarry.stopCell,.input false])
  let flags := (shape.zip mask).flatMap fun (d,b) => List.replicate d true ++ [b]
  PairCell.tape (fun i => flags[(i-2).toNat]?.getD true) (frame x) (frame y)

private def rows : IO Unit := do
  let mut comparisons := 0
  let mut total := 0
  let mut yes := 0
  let mut mx := 0
  for shape in [[1],[1,1,1],[2,2],[2,1,3],[2,2,2]] do
    let ps := profiles shape
    let menu := shape.flatMap fun d => List.replicate d true ++ [false]
    let i := menu.length+1
    for m in [:2^shape.length] do
      let mask := bits shape.length m
      for x in ps do
        for y in ps do
          let _ ← check MaskControl.machine (compareTape shape mask x y) i i
            (agrees mask x y) (2*menu.length+2) true
          comparisons := comparisons+1
      let cases := if ps.length == 8 then [0,255,90,165,1,128,24,231] else List.range (2^ps.length)
      for b in cases do
        let hits := bits ps.length b
        let s := FrameLayout.input menu mask hits [.work 2] [.input false,.work 1] [.work 0]
        let truth := wins mask ps hits
        let t ← check FrameQuery.machine s i i truth (FrameQuery.cost shape.length menu.length ps.length)
        total := total+1
        if truth then yes := yes+1
        mx := max mx t
  IO.println s!"comparisons={comparisons} queries={total} yes={yes} no={total-yes} max={mx}"

private def fields : IO Unit := do
  let mut total := 0
  let mut mx := 0
  for q in [1,2,3,4,5,7,8,9,16,17] do
    for i in List.finRange q do
      for b in [false,true] do
        for j in [1,9] do
          let suffix := if j == 1 then [] else [true,false,true]
          let w := List.replicate j false ++ (bits (indexWidth q) i.val).reverse ++ suffix
          let r : RegionPass.Report q :=
            ⟨Vector.ofFn fun a => if a == i then b else !b,0,0⟩
          let t ← check HitCall.machine (HitField.tape w r j) (HitField.top q)
            (HitField.top q+i.val+1) b (HitCall.cost j i) true
          total := total+1
          mx := max mx t
  IO.println s!"field lookups={total} max={mx}"

def main : IO Unit := do
  fields
  rows
