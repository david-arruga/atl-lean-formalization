import ATL.Complexity.SharedCosts
/-! A diagnostic for a decoded one-state table with only forced players.
Validate the shape, then query its unique profile directly. This checks
a separate fixture path and does not benchmark the general converter. -/
open ATL.Encoding ATL.Complexity

def main : IO Unit := do
  for k in [1,8,32,64] do
    let bits := List.replicate k true ++ [false,true,false,true,false,false,true] ++
      (List.replicate k [true,false]).flatten ++ [false,false,true,true] ++
      List.replicate k false ++ [false,false,false,false]
    let some x := decodeGame bits | throw (IO.userError "bad word")
    let s : Fin x.states.val := ⟨0,x.states.property⟩
    let j := fun i : Fin x.players.val => (⟨0,((x.rows s).menus i).property⟩ : Fin ((x.rows s).menus i).val)
    let row := x.rows s
    unless x.states.val == 1 && (List.finRange x.players.val).all (fun i => (row.menus i).val == 1) do
      throw (IO.userError "not singleton")
    let table : SharedTable.Dense x.players.val x.states.val x.atoms.val :=
      ⟨Vector.replicate x.states.val (Vector.ofFn row.menus),
       Vector.replicate x.states.val row.labels,Vector.replicate x.states.val #[row.next j]⟩
    let some [v] := SharedSchedule.execute table x.formula | throw (IO.userError "stack")
    unless v[x.start.val] do throw (IO.userError "expected true")
  IO.println "singleton=4"
