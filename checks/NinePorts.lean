import ATL.Complexity.FiniteInstruction

/-! Execute loads and stores on all nine ports. Exercise the last
address, every alias comparison, and dirty unused words. -/
open ATL.Complexity WordISA FinitePorts FiniteInstruction

private def ports : List Port := [.key,.value,.head,.degree,.link,.item,.ids,.bits,.tmp]

def main : IO Unit := do
  let junk := fun i : Nat => 1000+i
  let m : Mem := ⟨⟨junk,junk⟩,⟨junk,junk,junk,junk⟩,junk,junk,junk⟩
  let mut checked := 0
  for b in [0,1,3,7,15] do
    for p in ports do
      for j in [:b+1] do
        let a : Args := ⟨j,b-j,0,0,0⟩
        let code : Nat → Ins Nat
          | 0 => .save p .n .e 1
          | 1 => .load .i p .n 2
          | _ => .stop
        let s : State Nat := ⟨0,zero,m⟩
        let y := WordPath.iterate (step a code) 2 (FiniteInstruction.project b s)
        unless y.f.i == b-j && y.pc == 2 do throw (IO.userError "read")
        for r in ports do
          for i in List.finRange (b+1) do
            let expected := if same p r && i.val == j then b-j else b
            unless (y.mem r i).val == expected do throw (IO.userError "frame")
            checked := checked+1
  IO.println s!"ports=9 checks={checked}"
