import ATL

/-! Native regression for the smallest horizon. Check actual entries
against the two nested loops, independently of PairTraversal.coords. -/
open ATL.Complexity ATL.Complexity.Adjacent ATL.Complexity.BinaryCounter

private def checkWalk (w : List Bool) (c : Nat) : IO Unit := do
  let k := 0
  let R := PairTraversal.loop k
  let m := PairTraversal.machine c k
  let size := ClockPower.states c k + (ClockRound.program k).n + (ClaimInit.clearTime k).n
  let home := offset c 4 w
  let lim := offset c 5 w
  let write := fun j (v : Nat) t => layout (offset c j w) ((List.range (widthAt c w)).map v.testBit) t
  let tape := fun i j => write 2 j (write 1 i (write 0 1 (bank c w 5)))
  let mut z := m.initial w
  let mut count := 0
  let mut high := 0
  let mut before := 0
  for step in [:1000000] do
    if m.halt z.control then break
    if z.control.val >= size then
      unless offset c 0 w <= z.head && z.head <= home && z.input.val == 0 do throw (IO.userError "bounds")
    if z.control.val == size + R.runOn.start.val then
      if count == 0 then before := high+1
      unless count < 16 && z.head == home &&
          (List.range (lim+1)).all (fun x => z.tape x == tape (count/8) (count%8) x) do
        throw (IO.userError s!"bad pair {count}")
      count := count+1
    let (u,f) := m.tick z
    if f.isSome then throw (IO.userError "output")
    high := max high u.head
    z := u
    -- Refresh the visited prefix to keep the tape lookup cost bounded.
    if step % 32 == 31 then
      let cells := ((List.range (high+1)).map z.tape).toArray
      z := { z with tape := fun i => (cells[i]?).getD .blank }
  unless m.halt z.control && count == 16 && z.control.val == size + (R.exit true).val &&
      high+1 == before && before <= lim && z.head == home && z.input.val == 0 &&
      (List.range (lim+1)).all (fun x => z.tape x == tape 2 0 x) do throw (IO.userError "final")
  IO.println s!"{w} produced {count} pairs, {high+1} cells"

def main : IO Unit := do
  checkWalk [] 4
  checkWalk [false] 2
