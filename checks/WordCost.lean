import ATL.Encoding.SweepSchedule

/-! Independent finite checks for the binary evaluator. The two-state
oracle uses direct truth conditions, not the library's fixed-point code. -/
open ATL.Encoding

private def unary (n : Nat) : Word := List.replicate n true ++ [false]
private def tag (s : String) : Word := s.toList.map (· == '1')
private def choices := [0,1,2,3]

/-- Joint move j has digits j/2 and j%2. Compare only members' digits. -/
private def force (mask : Nat) (win : Nat → Bool) : Bool :=
  choices.any fun j => choices.all fun l =>
    (mask.testBit 0 && j/2 != l/2) || (mask.testBit 1 && j%2 != l%2) || win l

private def shortWords : IO Unit := do
  let mut count := 0
  let mut valid := 0
  for n in [:16] do
    for v in [:2^n] do
      let w := (List.range n).map v.testBit
      let (fields,res) := FlatEval.compute w
      unless res.isSome == (decodeGame w).isSome && res.any WordEval.Result.value == modelCheck w &&
          fields ≤ n+1 do
        throw (IO.userError s!"validation {n} {v}")
      if res.isSome then valid := valid+1
      count := count+1
  unless count == 65535 && valid == 2 do throw (IO.userError s!"counts {count} {valid}")
  IO.println s!"short words: {count}, valid: {valid}"

private def tables : IO Unit := do
  let mut count := 0
  let mut yes := 0
  let mut peak := 0
  let p := tag "0000"
  let neg := tag "001" ++ p
  let two := unary 2
  for table in [:256] do
    let dest := fun s j => (table.testBit (4*s+j)).toNat
    for labels in choices do
      let holds := labels.testBit
      let row := fun s => [holds s] ++ two ++ two ++ choices.map fun j => table.testBit (4*s+j)
      for start in [:2] do
        let game := two ++ unary 1 ++ two ++ [start == 1] ++ row 0 ++ row 1
        for c in choices do
          let mask := [c.testBit 0,c.testBit 1]
          let pre := force c fun j => holds (dest start j)
          let preNeg := force c fun j => !(holds (dest start j))
          let here := holds start
          -- With two states, if only one satisfies p, G p must keep that
          -- state forever. If only one satisfies the goal, the other
          -- state cannot wait for progress through a third one.
          for (f,expected,n,sweeps) in [
              (tag "011" ++ mask ++ p,pre,2,1),
              (tag "100" ++ mask ++ p,here && pre,2,2),
              (tag "101" ++ mask ++ neg ++ p,here || pre,4,2),
              (tag "101" ++ mask ++ p ++ neg,!here || preNeg,4,2)] do
            let w := game ++ f
            let (fields,some r) := FlatEval.compute w | throw (IO.userError "unexpected rejection")
            unless r.value == expected && r.instructions == n && r.sweeps == sweeps &&
                r.probes ≤ 8*sweeps && fields ≤ w.length do
              throw (IO.userError s!"case {table} {labels} {start} {c} {f} {repr r}")
            count := count+1
            if r.value then yes := yes+1
            peak := max peak r.probes
  unless count == 32768 do throw (IO.userError "incomplete enumeration")
  IO.println s!"pointed cases: {count}, true: {yes}, peak probes: {peak}"

def main : IO Unit := do
  shortWords
  tables
