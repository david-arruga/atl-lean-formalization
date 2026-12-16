import ATL.Complexity.NextAnswer

/-! Independent Boolean oracle for the primitive X call.
Use dirty scratch arrays and nonzero source and result offsets. -/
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
        let junk := fun _ : Nat => 333
        let child := fun j : Nat => if 2 ≤ j && j < 4 then (t.testBit (j-2)).toNat else 333
        let s : RegionProgram.State := ⟨3,⟨2,fun j => if j == 1 then 1 else 0,child⟩⟩
        let v := NextInterface.invoke 2 8 z s ⟨junk,junk,junk,junk⟩ junk
        unless v.top == 2 && v.ids 1 == 3 && v.ids 0 == 0 do throw (IO.userError "stack")
        for j in [0,1,2,3,4,5,8] do
          unless v.bits j == child j do throw (IO.userError "frame")
        for i in List.finRange 2 do
          let expected := force n m i.val T
          unless v.bits (6+i.val) == expected.toNat do
            throw (IO.userError s!"X at {n} {m} {t} {i}")
          bits := bits+1
          yes := yes+expected.toNat
  IO.println s!"games=256 masks=4 bits={bits} yes={yes}"
