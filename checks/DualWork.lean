import ATL.Complexity.StrategicAnswer

/-! Inspect both ordered directions and the full mutable work banks.
Use different garbage in each direction and check stack behaviour
against the earlier counter implementation. -/
open ATL ATL.Complexity IndexMemory

private def dirty (x : Nat) : Rows :=
  ⟨fun _ => x,fun _ => x+1,fun _ => x+2,fun _ => x+3⟩

private def test {n : Nat} (q : Nat) (es : WorklistMap.Edges n) : IO (Nat × Nat) := do
  let a : WordISA.Args := ⟨n,es.length,q,0,3⟩
  let x := EndpointBanks.fromEdges es
  let g : IndexBuild.Store := ⟨dirty 900,dirty 950⟩
  let cpu := DualPass.machine a x
  let mut z := DualPass.enter x false g
  let mut f := 0
  let mut r := 0
  for _ in [:DualLayout.fuel a] do
    if cpu.halt z then break
    match z with
    | .active true _ _ => r := r+1
    | _ => f := f+1
    z := cpu.tick z
  let .done t := z | throw (IO.userError "timeout")
  unless f == 4*n+11*es.length+6 && r == f do throw (IO.userError "index length")
  let graph := Attractor.Indexed.build es
  for (rows,old,ref) in [(t.out,g.out,graph.succ),(t.incoming,g.incoming,graph.pred)] do
    unless rows.head n == old.head n && rows.degree n == old.degree n &&
        rows.link 0 == old.link 0 && rows.item (es.length+1) == old.item (es.length+1) do
      throw (IO.userError "untouched")
    for i in List.finRange n do
      let mut ptr := rows.head i.val
      unless rows.degree i.val == (ref i).length do throw (IO.userError "degree")
      for u in ref i do
        unless 0 < ptr && ptr ≤ es.length && rows.item ptr == u.val && rows.link ptr < ptr do
          throw (IO.userError "order")
        ptr := rows.link ptr
      unless ptr == 0 do throw (IO.userError "termination")
  let garbage : PendingStack.Work := ⟨fun _ => 999,fun _ => 998,fun _ => 997⟩
  let mut peak := 0
  let mut cost := 0
  for b in [false,true] do
    for phase in [:4] do
      let child := fun j : Nat => if 3 ≤ j && j < 3+q then
        (phase == 0 || (phase == 2 && j == 3) || (phase == 3 && j+1 == 3+q)).toNat else 999
      let bit := fun i : Fin q => child (3+i.val) == 1
      let expected := CounterSolve.run (n := n) t (SparseSolve.owner q b)
        (SparseSolve.target (WorkCode.goal b bit)) garbage (3*n+2*es.length+2)
      let machine := WorkCode.cpu a b
      let mut v := WorkFinish.start t child garbage
      let mut ticks := 0
      while !machine.halt v && ticks < WorkFinish.fuel a do
        match v.pc with
        | .pop | .send => peak := max peak v.f.i
        | _ => pure ()
        v := machine.tick v
        ticks := ticks+1
      unless machine.halt v && peak ≤ n+es.length do throw (IO.userError "work bound")
      cost := max cost ticks
      for j in [:n+es.length+2] do
        unless v.m.ids j == expected.w.seen j && v.m.bits j == expected.w.pending j &&
            v.m.tmp j == expected.w.stack j do throw (IO.userError "counter state")
  return (peak,cost)

def main : IO Unit := do
  let _ ← test (n := 0) 0 []
  let _ ← test (n := 4) 2 []
  let _ ← test (n := 2) 1 [(0,0),(1,1)]
  let _ ← test (n := 4) 2 [(0,2),(0,2),(1,3),(2,0),(2,1),(3,3)]
  let (p,t) ← test (n := 2) 1 (List.replicate 64 (1,0))
  let (q,u) ← test (n := 64) 64 ((63,63) :: (List.finRange 63).map fun i => (i.castSucc,i.succ))
  IO.println s!"graphs=6 calls=48 parallel={p}/{t} chain={q}/{u}"
