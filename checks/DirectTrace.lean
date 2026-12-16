import ATL.Complexity.RegionCharge

/-! Inspect first halt and rank order on a singleton game.
Keep the same 64 mask positions as the active prefix tree grows.
Select only the innermost and outermost active players. -/
open ATL.Complexity ATL.Encoding

private def ticks {α : Type} (a : WordPath.Machine α) (s : α) (limit : Nat) : IO (Nat × α) := do
  let mut z := s
  for i in [:limit+1] do
    if a.halt z then return (i,z)
    z := a.tick z
  throw (IO.userError "timeout")

def main : IO Unit := do
  for n in [:7] do
    let m := 2^n
    let v : Vector Block.Positive 64 := Vector.ofFn fun i =>
      if i.val%10 == 3 && i.val/10 < n then ⟨2,by decide⟩ else ⟨1,by decide⟩
    let d : SharedTable.Dense 64 1 0 :=
      ⟨#v[v],#v[#v[]],#v[Array.replicate m 0]⟩
    let (a,t) ← ticks (DenseMachine.machine d) DenseTrace.start 67
    let .done data := t | throw (IO.userError "setup")
    unless a == 67 && data.m == m && data.rows.size == 1 do throw (IO.userError "setup count")
    let some (_,u) := DenseSetup.setup d | throw (IO.userError "directory")
    let mask := fun i : Fin 64 => i.val == 3 || i.val+7 == n*10
    let w := EndpointMachine.writer u mask (fun _ => false) m
    let (b,z) ← ticks w (.load 0 1 ⟨⟨fun _ => 99,fun _ => 99⟩,m⟩) (10*m+1)
    let .done limit out := z | throw (IO.userError "writer")
    -- A full binary tree has m leaves and m-1 internal nodes.
    unless b == 1+n+m+6*(m-1)+4 && limit == 1+2^(min 2 n) && out.left == 0 do
      throw (IO.userError "writer count")
    for j in [:m] do
      let rank := if n ≤ 1 then j else 2*(j/(m/2)) + j%2
      unless EndpointSlice.atSlot out.mem (2*m-j) == (0,1+rank) &&
          EndpointSlice.atSlot out.mem (m-j) == (1+rank,0) do
        throw (IO.userError "rank")
    IO.println s!"active={n} volume={m} setup={a} writer={b}"
