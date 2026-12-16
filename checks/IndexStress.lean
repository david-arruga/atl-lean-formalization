import ATL.Complexity.SharedCosts

/-! Inspect index traversal and counter completion from dirty storage.
Graphs include isolated vertices, loops, duplicate edges and long chains.
Check the full mark bank and the first halt, before any fuel padding. -/
open ATL ATL.Complexity Attractor.Indexed IndexMemory

private def dirty : Rows := ⟨fun _ => 999,fun _ => 999,fun _ => 999,fun _ => 999⟩
private def garbage : PendingStack.Work := ⟨fun _ => 999,fun _ => 999,fun _ => 999⟩

private def check {n : Nat} (es : WorklistMap.Edges n) : IO (Nat × Nat) := do
  let a := EndpointBanks.fromEdges es
  let E := es.length
  let g := WordSolve.both a n E ⟨dirty,dirty⟩
  let ref := build es
  for (r,bank) in [(g.out,a),(g.incoming,EndpointBanks.swap a)] do
    let mut c : IndexKernel.State := ⟨.reset n,dirty⟩
    let m := IndexKernel.machine bank E
    for _ in [:IndexPasses.ticks n E] do
      if m.halt c then throw (IO.userError "early stop")
      c := m.tick c
    unless m.halt c do throw (IO.userError "index timeout")
    for v in List.finRange n do
      unless r.head v.val == c.rows.head v.val && r.degree v.val == c.rows.degree v.val do
        throw (IO.userError "index mismatch")
  for i in List.finRange n do
    for (r,xs) in [(g.out,ref.succ i),(g.incoming,ref.pred i)] do
      let m := IndexScan.machine r
      let mut c : IndexScan.State := ⟨.start i.val,0,[999]⟩
      for _ in [:4*xs.length+3] do
        if m.halt c then throw (IO.userError "short row")
        c := m.tick c
      unless m.halt c && c.trace == (xs.map Fin.val).reverse ++ [999] &&
          c.degree == xs.length do throw (IO.userError "row mismatch")
  let mut peak := 0
  let mut ticks := 0
  for i in [:4] do
    let owner := fun x : Fin n => i == 0 || (i > 1 && x.val%2 == i-2)
    for j in [:4] do
      let target := fun x : Fin n => j == 0 || (j == 2 && x.val+1 == n) || (j == 3 && x.val == 0)
      let m := CounterKernel.machine g owner target
      let mut c : CounterKernel.State := ⟨.init n,garbage⟩
      let mut d := 0
      while !(m.halt c) && d < 3*n+2*E+2 do
        match c.pc with
        | .pop k | .sendRow _ _ k =>
          if k > n+E then throw (IO.userError "stack overflow")
          peak := max peak k
        | _ => pure ()
        c := m.tick c
        d := d+1
      unless m.halt c do throw (IO.userError "timeout")
      ticks := max ticks d
      let z := solve es owner target
      for v in List.finRange n do
        unless c.w.seen v.val == (z.counters.seen v).toNat &&
            c.w.pending v.val == z.counters.left v do throw (IO.userError "counter mismatch")
  return (peak,ticks)

def main : IO Unit := do
  let _ ← check (n := 0) []
  let _ ← check (n := 4) []
  let _ ← check (n := 1) [(0,0)]
  let _ ← check (n := 3) [(0,1),(0,1),(0,2),(2,0),(2,2)]
  let (p,t) ← check (n := 2) (List.replicate 64 (1,0))
  let chain := (List.finRange 63).map fun i => (i.castSucc,i.succ)
  let (q,u) ← check ((63,63) :: chain)
  IO.println s!"graphs=6 solves=96 duplicatePeak={p} duplicateTicks={t} chainPeak={q} chainTicks={u}"
