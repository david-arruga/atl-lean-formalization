import ATL.Complexity.FlatHardness

namespace ATL.Complexity.FlatSAT.Tests
open Encoding ATSClauses

-- A universal bit must be copied by a later existential bit.
def copy : CNF.Form 2 := [[(0,false),(1,true)],[(0,true),(1,false)]]

example : holds 0 1 copy := by
  refine ⟨fun _ => false,fun y => ⟨fun _ => y 0,?_,?_⟩⟩
  · intro i e
    simp [Flat.union,show i.val = 0 by omega]
  · cases y 0 <;> simp [CNF.Holds,copy]

example : ¬holds 0 1 [[((0 : Fin 1),true)]] := by
  rintro ⟨x,g⟩
  obtain ⟨v,h,u⟩ := g (fun _ => false)
  have e : v 0 = false := h 0 (by decide)
  simp [CNF.Holds,e] at u

example : language (print 0 1 copy (by decide) (by decide)) ↔ holds 0 1 copy :=
  print_iff ..

example : ¬language [] := by
  rintro ⟨x,h,_⟩
  exact nonempty x ((decodeFormula_iff ..).mp h).symm

example {L : Language} (h : InSigma3P L) : HardWriter.Reduces L language := hardness h

#guard (decodeFormula (print 0 1 copy (by decide) (by decide))).isSome
#guard !(decodeFormula (print 0 1 copy (by decide) (by decide) ++ [false])).isSome
#guard !(decodeFormula (print 0 1 copy (by decide) (by decide)).dropLast).isSome
#guard (matrix 1 (0 : Fin 1) []).decode.nodeCount == 12
#guard (matrix 1 (0 : Fin 1) [[]]).decode.nodeCount == 21
#guard (mask 0 1).toList == [false]
#guard (mask 2 0).toList == [true,true]
#guard (mask 2 3).toList == [true,true,false,false,false]
#guard (tree (query 1 1 (p:=0) 0 copy)).length > 0

end ATL.Complexity.FlatSAT.Tests
