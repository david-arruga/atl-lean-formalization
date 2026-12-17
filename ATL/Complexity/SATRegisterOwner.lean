import ATL.Complexity.SATRegisterBit

/-! Addressed coalition membership for explicit and generated slots. -/
namespace ATL.Complexity.SATRegisterOwner
open Encoding SATCanvas SATRegisterAddress SATRegisterEqual SATSlotCoverage
open SATSlotLogic SATSlotSite SATVirtual SATIntervals TypeElimination.Voting

variable (x : FormulaInput) {j : Index x} {i : Nat} {g : Bool}
local notation "B" => List.length (encodeFormula x)

theorem inside (h : Address x j i g) (u : Fin x.players) : i+3+u.val < B := by
  obtain ⟨_,_,_,_,_,gap⟩ := site x i g h.enabled
  obtain ⟨l,r⟩ := SATLocate.bounds x _ gap.2.1
  omega

theorem bit (h : Address x j i g) (u : Fin x.players) :
    (encodeFormula x)[i+3+u.val]'(inside x h u) = (ownerOf x.tree j)[u.val] := by
  have e := owner x h
  have len := congrArg List.length e
  simp only [mask,List.length_take,List.length_drop,Vector.length_toList] at len
  have lo : 3+u.val < (source x i).length := by omega
  have m := congrArg (fun w : Word => w[u.val]?) e
  simp only [mask,List.getElem?_take,if_pos u.isLt,List.getElem?_drop] at m
  rw [source,slice,List.length_take] at lo
  simp only [source,slice,List.getElem?_take,if_pos (by omega :
    3+u.val < stop x.players x.atoms (encodeFormula x) i - i),List.getElem?_drop,
    ← Nat.add_assoc] at m
  rw [List.getElem?_eq_getElem (inside x h u),List.getElem?_eq_getElem
    (by simp : u.val < (ownerOf x.tree j).toList.length)] at m
  simpa using m

theorem call (a b : Ink) (h : Address x j i g) (u : Fin x.players) :
    Runs SATRegisterBit.machine i (input x a b u.val) (ownerOf x.tree j)[u.val]
      (SATRegisterBit.clock B) := by
  rw [← bit x h u]
  exact SATRegisterBit.call x a b i u.val (inside x h u)

end ATL.Complexity.SATRegisterOwner
