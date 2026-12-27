import ATL.Complexity.ImplicitClass

namespace ATL.Complexity.Implicit.Projection.Tests
open Encoding ATSClauses

private def f : CNF.Form 2 := [[(0,true)],[(0,false),(1,false)]]
private def eqv : CNF.Form 2 := [[(0,true),(1,false)],[(0,false),(1,true)]]
#guard Boolean.satisfy (reject ([] : CNF.Form 1)) (fun _ => false) == false
#guard Boolean.satisfy (reject ([[]] : CNF.Form 1)) (fun _ => false)
#guard !(Boolean.satisfy (reject f) (fun i => i == 0))
#guard Boolean.satisfy (reject f) (fun _ => true)
#guard Boolean.satisfy (reject f) (fun _ => false)
#guard (first 1 2 0) && !(first 1 2 1)
#guard !(first 0 2 0)
#guard first 2 2 1
#guard (Wire.put (Boolean.guard (reject f)) []) ==
  f.flatMap term ++ [false,true,false,false,false,false]
#guard (Wire.decode (Wire.printQuery (first 1 2) (reject f) (by decide))).isSome

example : Boolean.truth (first 1 2) (reject f) := by
  refine ⟨fun _ => false,fun y => ?_⟩
  rfl

example : ¬ Boolean.truth (first 1 2) (reject eqv) := by
  rintro ⟨x,h⟩
  have t := h (fun _ => x 0)
  simp [eqv,reject,missed,Boolean.satisfy,Listed.Relation.VM.Expr.eval,
    Listed.Relation.VM.Expr.fold,Listed.Relation.VM.combine,first] at t

example {L : Language} (h : InSigma2P L) : HardWriter.Reduces L Wire.Pre := preHard h

end ATL.Complexity.Implicit.Projection.Tests
