import ATL.Complexity.TreeFrontierSharp

/-! Compare the pending list at every compiler tick with an independent
structural peak calculation. Enumerate ordered shapes by size. -/
open ATL ATL.Complexity

private abbrev F := InputFormula 2 1

private def peak : F → Nat
  | .atom _ => 1
  | .neg f | .next _ f | .always _ f => peak f
  | .disj f g | .until _ f g => max (peak f+1) (peak g)

private def check (f : F) : IO Nat := do
  let junk := fun i : Nat => i+19
  let b : PrefixImage.Image := ⟨7,junk,junk,fun _ => junk⟩
  let mut z := TreeCompile.initial b f
  let mut high := 0
  for _ in [:PrefixBuildTrace.cost (Encoding.Instructions.code f)] do
    high := max high (TreeFrontier.pending z).length
    z := TreeBuilder.tick z
  unless (TreeBuilder.machine 2 1).halt z && high == peak f &&
      high ≤ (f.decode.nodeCount+1)/2 && (TreeFrontier.pending z).isEmpty do
    throw (IO.userError "frontier")
  return high

def main : IO Unit := do
  let a : F := .atom 0
  let mut table : Array (List F) := #[[],[a]]
  let mut count := 0
  let mut tight := 0
  for n in [1:11] do
    if n > 1 then
      let mut row := (table[n-1]!).map (InputFormula.next #v[false,true])
      for j in [1:n-1] do
        for f in table[j]! do
          for g in table[n-1-j]! do
            row := (InputFormula.until #v[true,false] f g) :: row
      table := table.push row
    let mut best := 0
    for f in table[n]! do
      let high ← check f
      best := max high best
      count := count+1
      if high == (n+1)/2 then tight := tight+1
    unless best == (n+1)/2 do throw (IO.userError "maximum")
  let mut l := a
  let mut r := a
  let mut u := a
  for i in [:64] do
    l := .disj l a
    r := .disj a r
    u := .always #v[true,true] (.neg u)
    unless (← check l) == i+2 && (← check r) == 2 && (← check u) == 1 do
      throw (IO.userError "skew")
  IO.println s!"shapes={count} tight={tight} left=65 right=2 unary=1"
