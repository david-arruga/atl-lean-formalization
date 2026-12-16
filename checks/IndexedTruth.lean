import ATL.Complexity.IndexedAnswer

/-! Full driver against a two-state oracle. Outside a singleton
goal only one state remains, so an adversary able to keep play there
for one turn can repeat that answer indefinitely. Dually, maintaining
a singleton invariant amounts to forcing a return to its only state. -/
open ATL ATL.Complexity

private def game (n t g : Nat) : SharedTable.Dense 2 2 2 :=
  ⟨Vector.replicate 2 (Vector.replicate 2 ⟨2,by decide⟩),
   Vector.ofFn fun i => #v[t.testBit i.val,g.testBit i.val],
   Vector.ofFn fun s =>
    ((List.range 4).map fun j => if n.testBit (4*s.val+j) then 1 else 0).toArray⟩

private def force (n a t i : Nat) : Bool :=
  let v := fun j => t.testBit (n.testBit (4*i+j)).toNat
  match a with
  | 0 => v 0 && v 1 && v 2 && v 3
  | 1 => (v 0 && v 1) || (v 2 && v 3)
  | 2 => (v 0 && v 2) || (v 1 && v 3)
  | _ => v 0 || v 1 || v 2 || v 3

private def check (n a t g : Nat) (f : InputFormula 2 2) (expect : Nat → Bool) : IO Nat := do
  let junk := fun i : Nat => 301+i
  let code := RegionRoot.code f
  let y : NextDriver.Input 2 2 2 := ⟨game n t g,code,⟨junk,junk⟩,junk,junk,junk⟩
  let some w := IndexedAnswer.run y (IndexedPath.budget 2 2 8 code.size)
    | throw (IO.userError "timeout")
  unless w 0 == (expect 0).toNat && w 1 == (expect 1).toNat && w 2 == junk 2 do
    throw (IO.userError s!"mismatch {n} {a} {t} {g}")
  return w 0 + w 1

def main : IO Unit := do
  let mut yes := 0
  let mut bits := 0
  for n in [:256] do
    for a in [:4] do
      let c := Vector.ofFn fun i : Fin 2 => a.testBit i.val
      for t in [:4] do
        let x := force n a t
        yes := yes + (← check n a t 0 (.next c (.atom 0)) x)
        yes := yes + (← check n a t 0 (.always c (.atom 0)) (fun i => t.testBit i && x i))
        bits := bits+4
        for g in [:4] do
          yes := yes + (← check n a t g (.until c (.atom 1) (.atom 0))
            (fun i => t.testBit i || (g.testBit i && x i)))
          bits := bits+2
  IO.println s!"games=256 masks=4 bits={bits} yes={yes}"
