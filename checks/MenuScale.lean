import ATL.Complexity.MenuBatch

/-! Inspect the separation on exact GameInput values with four
self-loops. The prepared query clock is independent of the signature. -/
open ATL.Complexity

def main : IO Unit := do
  let junk := fun i : Nat => 90+i
  let t : MenuBanks.Table := fun _ => ⟨37,junk,junk⟩
  let mut last := 0
  for k in [1,2,4,8,16,32,64] do
    let x := MenuForced.loops (k-1) 3 2
    let y := MenuSeparation.input x ⟨junk,junk⟩ junk junk junk
    let d := y.data
    let some c := MenuCache.build d t | throw (IO.userError "timeout")
    let boot := MenuMeter.buildTime d t
    let query := MenuMeter.queryTime c y
    let clock := boot+1+query
    unless c.volume == 4 && boot == 4*(4*k+6)+1 &&
        (last == 0 || last == query) do throw (IO.userError "clock")
    for j in [:4] do
      unless (c.rows j).size == 0 && (c.rows j).player 0 == junk 0 do
        throw (IO.userError "forced")
    let some w := MenuAnswer.run t y clock | throw (IO.userError "timeout")
    unless w 0 == 1 && w 3 == 1 && w 4 == junk 4 &&
        (MenuAnswer.run t y (clock-1)).isNone && (MenuReuse.run c y (query-1)).isNone do
      throw (IO.userError "stop")
    IO.println s!"players={k} setup={boot} query={query} total={clock}"
    last := query
