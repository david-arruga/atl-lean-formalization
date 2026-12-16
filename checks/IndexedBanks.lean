import ATL.Complexity.IndexedAnswer

/-! Independent binary rank arithmetic and guard addressing. Every
endpoint slot is checked, including the first and last profile.
The live guard is in row one, the unrelated goal is in row two. -/
open ATL.Complexity

private def table (n : Nat) : SharedTable.Dense 2 2 0 :=
  ⟨Vector.replicate 2 (Vector.replicate 2 ⟨2,by decide⟩),
   Vector.replicate 2 (Vector.replicate 0 false),
   Vector.ofFn fun s =>
    ((List.range 4).map fun i => if n.testBit (4*s.val+i) then 1 else 0).toArray⟩

private def dirty : IndexKernel.Input := ⟨fun i => 87+i,fun i => 37+i⟩

private def check (n a g : Nat) : IO Unit := do
  let d := EndpointDirectory.pack (DirectoryScan.compile (table n))
  let s : RegionProgram.State :=
    ⟨3,⟨2,fun j => if j == 1 then 1 else 2,fun j =>
      if 2 ≤ j && j < 4 then (g.testBit (j-2)).toNat else 0⟩⟩
  let mask := fun i : Fin 2 => a.testBit i.val
  let w := RowWriter.machine d mask s (some false) 8
  let start := RowWriter.Reg.load (q := 2) 0 2 ⟨dirty,8⟩ (fun i => (71+i,93+i))
  let .done limit c := WordPath.execute w (108*8+1) start
    | throw (IO.userError "timeout")
  let width := [1,2,2,4][a]!
  unless limit == 2+2*width && c.left == 0 do throw (IO.userError "cursor")
  for i in [:8] do
    let src := i/4
    let rank := [0,(i/2)%2,i%2,i%4][a]!
    let v := 2+src*width+rank
    let dst := if g.testBit src then (n.testBit i).toNat else src
    unless EndpointSlice.atSlot c.mem (16-i) == (src,v) &&
        EndpointSlice.atSlot c.mem (8-i) == (v,dst) do
      throw (IO.userError s!"slot {n} {a} {g} {i}")
  for j in [0,17,50] do
    unless EndpointSlice.atSlot c.mem j == EndpointSlice.atSlot dirty j do
      throw (IO.userError "sentinel")

def main : IO Unit := do
  let mut runs := 0
  for n in [:256] do
    for a in [:4] do
      for g in [:4] do
        check n a g
        runs := runs+1
  IO.println s!"runs={runs} slots={16*runs} sentinels={3*runs}"
