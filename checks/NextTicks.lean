import ATL.Complexity.NextAnswer

/-! Inspect the first halt and count the input, child, temporary
and result transfers. Predict time directly from the raw edge list.
Include empty rows and a graph with no vertices. -/
open ATL ATL.Complexity IndexMemory

private def check {n : Nat} (q : Nat) (es : WorklistMap.Edges n) : IO Nat := do
  let e := es.length
  let real := (es.filter fun x => x.2.val < q).length
  let orig := (es.filter fun x => x.1.val < q).length
  let expected := 10*n+17*e+real+7*q+5*orig+18
  let a : WordISA.Args := ⟨n,e,q,1,1⟩
  let junk : Bank := fun _ => 999
  let m : WordISA.Mem := ⟨EndpointBanks.fromEdges es,⟨junk,junk,junk,junk⟩,
    fun j => if j == 0 then 0 else 999,fun j => if j < q then j%2 else 999,junk⟩
  let mut z := NextCall.init m
  let mut reads := 0
  let mut temp := 0
  let mut wrote := 0
  let mut saved := 0
  let mut endpoints := 0
  let mut t := 0
  let cpu := NextCode.cpu a
  while !(cpu.halt z) && t < NextExecution.fuel a do
    match NextCode.code z.pc with
    | .load _ .bits _ _ => reads := reads+1
    | .load _ .tmp _ _ => temp := temp+1
    | .load _ .key _ _ | .load _ .value _ _ => endpoints := endpoints+1
    | .save .tmp _ _ _ => wrote := wrote+1
    | .save .bits _ _ _ => saved := saved+1
    | _ => pure ()
    z := cpu.tick z
    t := t+1
  unless cpu.halt z && t == expected && reads == real && temp == orig &&
      wrote == n && saved == q && endpoints == 2*e do
    throw (IO.userError s!"trace {n} {q} {e} got {t} expected {expected}")
  let succs := fun i : Nat => (es.filter fun x => x.1.val == i).map fun x => x.2.val
  let mid := fun i => (succs i).all fun j => j < q && j%2 == 1
  for i in [:n] do
    unless z.m.tmp i == (mid i).toNat do throw (IO.userError "temporary")
  for i in [:q] do
    unless z.m.bits (q+i) == ((succs i).any mid).toNat && z.m.bits i == i%2 do
      throw (IO.userError "answer")
  unless z.m.tmp n == 999 && z.m.bits (2*q) == 999 && z.m.ids 0 == 1 do
    throw (IO.userError "bounds")
  return t

def main : IO Unit := do
  let a ← check (n := 0) 0 []
  let b ← check (n := 4) 2 []
  let c ← check (n := 1) 1 [(0,0)]
  let d ← check (n := 4) 2 [(0,2),(0,2),(2,0),(2,1),(3,3),(1,3)]
  let e ← check (n := 2) 1 (List.replicate 64 (0,1) ++ List.replicate 64 (1,0))
  let f ← check (n := 64) 32 ((List.finRange 63).map fun i => (i.castSucc,i.succ))
  IO.println s!"empty={a} isolated={b} loop={c} mixed={d} parallel={e} chain={f}"
