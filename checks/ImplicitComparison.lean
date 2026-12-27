import ATL.Complexity.ImplicitComparison

namespace ATL.Complexity.Implicit.Tests
open Encoding Guarded Boolean

private def mixed : Menus 2 := fun i =>
  if i = 0 then ⟨3,by decide⟩ else ⟨1,by decide⟩
private def first : Guarded.Row 2 1 2 :=
  ⟨#v[false],mixed,⟨[(.atom 0 2,1),(.top,0),(.top,1)],1⟩⟩
private def c : Assignment 2 := fun i => i == 0
private def z : Word := [true,true,false,false]
private def allOn : Assignment (Bank.count mixed) := fun _ => true
private def atom : Boolean.Formula 2 := .read (0,true)
private def eqv : Boolean.Formula 2 :=
  .gate false (.gate true atom (.read (1,true))) (.gate true (.read (0,false)) (.read (1,false)))

#guard (profile mixed z 0).val == 2
#guard (profile mixed [true,true,true] 0).val == 0
#guard (profile mixed [false,true] 1).val == 0
#guard (matrix first c target z []).out
#guard !(matrix first c target [] z).out
#guard !(matrix first (fun _ => false) target z []).out
#guard (matrix first (fun _ => false) target [] z).out
#guard (Bank.joint mixed allOn 0).val == 2
#guard (Bank.joint mixed allOn 1).val == 0
#guard satisfy (Bank.formula target first) allOn
#guard !(satisfy (Bank.formula target first) (fun _ => false))
#guard !(satisfy (Bank.signed mixed true (.atom 0 3)) allOn)
#guard satisfy (Bank.signed mixed false (.atom 0 3)) allOn
#guard satisfy eqv (fun _ => true)
#guard !(satisfy eqv c)

private theorem lose : ¬ truth c eqv := by
  rintro ⟨x,h⟩
  have a := h (fun _ => !(x 0))
  simp [eqv,atom,c,satisfy,Listed.Relation.VM.Expr.eval,Listed.Relation.VM.combine] at a

example : ¬ wins (row eqv 0) c target := mt (reduce c eqv 0).mp lose

end ATL.Complexity.Implicit.Tests
