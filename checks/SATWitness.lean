import ATL.Complexity.SATWitnessClock

/-! Compare both witness buffers with the reference layers, including
a self-supporting pending row and a goal reached one transition later. -/
open ATL ATL.Encoding ATL.Complexity ATL.TypeElimination ATL.TypeElimination.Voting

private def exercise (label : String) (e : Eventuality 2 2) : IO Unit := do
  let x : FormulaInput := ⟨2,2,e.claim⟩
  let rs := types e.claim
  let some parent := rs.find? (fun p => p.contains e.claim && e.pending p &&
      !p.contains e.goal && survivesNext e.claim p [p])
    | throw (IO.userError "missing pending cycle")
  let some leaf := rs.find? (fun p => p.contains e.claim && p.contains e.goal &&
      Eventuality.hasWitness e.claim e [parent,p] 0)
    | throw (IO.userError "missing child")
  let mut count := 0
  for bank in [[parent],[parent,leaf],[leaf,parent],[parent,parent,leaf]] do
    for h in [:bank.length+2] do
      let (now,old) := SATWitnessLayers.buffers x e bank h
      let expected := List.ofFn (Eventuality.layer e.claim e bank h)
      let prior := List.ofFn (Eventuality.layer e.claim e bank (h-1))
      unless now == expected && old == prior do throw (IO.userError "buffer mismatch")
      for i in List.finRange bank.length do
        unless SATWitnessPass.test x e bank now i == Eventuality.layer e.claim e bank (h+1) i do
          throw (IO.userError "profile pass")
        count := count+1
    for i in List.finRange bank.length do
      unless (survivesNext e.claim bank[i.val] bank && SATWitnessPass.answers x bank i) ==
          passes e.claim bank i do throw (IO.userError "elimination")
  let cycle := SATWitnessLayers.check x e [parent] 0
  let bits := (SATWitnessLayers.buffers x e [parent,leaf] 2).1
  unless !cycle && bits == [true,true] &&
      (SATWitnessLayers.buffers x e [parent,leaf] 1).1 == [false,true] do
    throw (IO.userError "wrong witness height")
  IO.println s!"{label} cells={count} cycle={cycle} layer2={bits}"

def main : IO Unit := do
  let a : InputFormula 2 2 := .atom 0
  let b : InputFormula 2 2 := .atom 1
  for c in [#v[false,false],#v[true,false],#v[false,true],#v[true,true]] do
    exercise s!"reach {c.toList}" (.reach c a b)
    exercise s!"escape {c.toList}" (.escape c a)
  let x : FormulaInput := ⟨2,2,a⟩
  unless (SATWitnessDirections.selected x (.reach #v[true,false] a b)).isEmpty &&
      (SATWitnessDirections.selected x (.escape #v[true,true] a)).isEmpty do
    throw (IO.userError "spurious direction")
  IO.println "zero slots: both filters empty"
