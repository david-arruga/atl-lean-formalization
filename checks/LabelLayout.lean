import ATL.Complexity.LabelBootAnswer

/-! All rectangular Boolean layouts up to three by three.
Count mismatches under a deliberate column-major interpretation. -/
open ATL.Complexity

def main : IO Unit := do
  let old := fun i : Nat => i+19
  let mut count := 0
  let mut bits := 0
  let mut wrong := 0
  for q in [:4] do
    for p in [:4] do
      for n in [:2^(q*p)] do
        let v := Vector.ofFn fun i : Fin q =>
          Vector.ofFn fun j : Fin p => n.testBit (i.val*p+j.val)
        let b := LabelConvert.run v old
        let cost := 5*q*p+3*q+1
        let a := LabelPack.machine v
        unless MenuMeter.ticks a (cost+1) (.load 0 0 old) == cost do
          throw (IO.userError "time")
        for i in [:q] do
          for j in [:p] do
            let expected := (n.testBit (i*p+j)).toNat
            unless b (i*p+j) == expected do throw (IO.userError "address")
            if b (j*q+i) != expected then wrong := wrong+1
            bits := bits+1
        for j in [q*p:q*p+3] do
          unless b j == old j do throw (IO.userError "tail")
        count := count+1
  unless wrong > 0 do throw (IO.userError "insensitive")
  IO.println s!"layouts={count} bits={bits} transposedErrors={wrong}"
