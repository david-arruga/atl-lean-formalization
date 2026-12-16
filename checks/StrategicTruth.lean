import ATL.Complexity.StrategicAnswer

/-! All two-state games with two players and binary actions.
Use direct truth-table tests, without the library predecessor or fixed
points. From outside a singleton goal there is only one state where a
play can wait, so the coalition must be able to force entry at once. -/
open ATL ATL.Complexity

def table (n : Nat) : SharedTable.Table 2 0 :=
  DirectoryScan.compile (k := 2) {
    menus := Vector.replicate 2 (Vector.replicate 2 ⟨2,by decide⟩)
    labels := Vector.replicate 2 (Vector.replicate 0 false)
    targets := Vector.ofFn fun s =>
      ((List.range 4).map fun i => if n.testBit (4*s.val+i) then 1 else 0).toArray
  }

def wins (m : Nat) (a b c d : Bool) :=
  match m with
  | 0 => a && b && c && d
  | 1 => (a && b) || (c && d)
  | 2 => (a && c) || (b && d)
  | _ => a || b || c || d

def force (n m s : Nat) (P : Fin 2 → Bool) :=
  let v := fun i => P (if n.testBit (4*s+i) then 1 else 0)
  wins m (v 0) (v 1) (v 2) (v 3)

private def junk : IndexMemory.Bank := fun _ => 999
private def dirty : IndexMemory.Rows := ⟨junk,junk,junk,junk⟩

private def call (z : EndpointWriter.Output) (goal : Nat) (guard : Option Nat) : IO (Vector Bool 2) := do
  let player := guard.isNone
  let ids := fun i : Nat => if i < 2 then i+1 else 999
  let bits := fun j : Nat =>
    if 2 ≤ j && j < 4 then (goal.testBit (j-2)).toNat
    else if 4 ≤ j && j < 6 then ((guard.getD 0).testBit (j-4)).toNat else 999
  let a : WordISA.Args := ⟨z.limit,16,2,if player then 1 else 2,3⟩
  let b : WordISA.Mem := ⟨z.mem,dirty,ids,bits,junk⟩
  let v := TemporalCPU.run a b player ⟨dirty,dirty⟩ ⟨junk,junk,junk⟩
  let r := TemporalCPU.output a player v
  unless r.top == 1 && r.ids 0 == 3 && r.ids 1 == 2 do throw (IO.userError "reference")
  for j in [0,1,2,3,4,5,8] do
    unless r.bits j == bits j do throw (IO.userError "frame")
  unless r.bits 6 ≤ 1 && r.bits 7 ≤ 1 do throw (IO.userError "output")
  return #v[r.bits 6 == 1,r.bits 7 == 1]

def main : IO Unit := do
  let mut bits := 0
  let mut yes := 0
  for n in [:256] do
    let d := table n
    for m in [:4] do
      let a := fun i : Fin 2 => m.testBit i.val
      let write := fun g => EndpointWriter.run (EndpointDirectory.pack d) a g 8
        ⟨fun _ => 17,fun _ => 19⟩
      let z := write (fun _ => true)
      for t in [:4] do
        let T := fun s : Fin 2 => t.testBit s.val
        let state : RegionProgram.State := ⟨1,⟨1,fun _ => 0,fun j => (t.testBit j).toNat⟩⟩
        let child := NextInterface.invoke 2 8 z state dirty junk
        let X := Vector.ofFn fun i : Fin 2 => child.bits (2+i.val) == 1
        let G ← call z t none
        for s in List.finRange 2 do
          let win := force n m s.val T
          unless X[s.val] == win && G[s.val] == (T s && win) do
            throw (IO.userError s!"X or G at {n} {m} {t} {s}")
          bits := bits+2
          yes := yes+X[s.val].toNat+G[s.val].toNat
        for p in [:4] do
          let P := fun s : Fin 2 => p.testBit s.val
          let U ← call (write P) t (some p)
          for s in List.finRange 2 do
            unless U[s.val] == (T s || (P s && force n m s.val T)) do
              throw (IO.userError s!"U at {n} {m} {t} {p} {s}")
            bits := bits+1
            yes := yes+U[s.val].toNat
  IO.println s!"games=256 masks=4 bits={bits} yes={yes}"
