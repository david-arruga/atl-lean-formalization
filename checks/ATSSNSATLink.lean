import ATL.Complexity.ATSSNSATLinkWriter

/-! The first answer is true because the missing answer at level
zero is supplied as false. Level one sees the true answer, so the
same CNF fails. The alias test uses the same variable everywhere. -/
namespace ATL.Complexity.ATSSNSAT.Link.Tests
open ATSClauses

private def f : CNF.Form 4 := [[(2,false)]]
private def slot (b : Bool) (t : Fin 2) : Fin 4 :=
  if b then ⟨t.val+2,by omega⟩ else ⟨t.val,by omega⟩

private def x := (prepare f slot).out
private def alias : Bool → Fin 2 → Fin 1 := fun _ _ => 0
private def noSlot : Bool → Fin 0 → Fin 0 := fun _ t => Fin.elim0 t

private def dump (g : ATSSNSAT.Instance 7 10 2) :=
  (List.finRange 2).map fun r =>
    (List.finRange 10).map fun j =>
      (List.finRange 3).map fun i => g.clause r j i

#guard dump x == dump (game f slot)
#guard dump x == dump (view f slot).out
#guard (List.finRange 2).map (answer x) == [true,false]
#guard ask x (fun _ => false) 1
#guard !(ask x (fun _ => true) 1)
#guard x.clause 0 (4 : Fin 10) 0 == (.inl (0 : Fin 7),false)
#guard x.clause 1 (4 : Fin 10) 0 == (.inl (0 : Fin 7),true)
#guard x.clause 0 (5 : Fin 10) 1 == (.inl (2 : Fin 7),false)
#guard x.clause 1 (5 : Fin 10) 0 == (.inl (2 : Fin 7),true)
#guard x.clause 1 (5 : Fin 10) 1 == (.inr 0,false)
#guard x.clause 1 (6 : Fin 10) 0 == (.inl (2 : Fin 7),false)
#guard x.clause 1 (6 : Fin 10) 2 == (.inr 0,true)
#guard x.clause 1 (9 : Fin 10) 2 == (.inl (3 : Fin 7),false)
#guard (List.finRange 2).map (answer (game [] alias)) == [true,false]
#guard (List.finRange 2).map (answer (game [[]] alias)) == [false,false]
#guard (view f slot).cost == 146
#guard (prepare f slot).cost == 146+384+2*(576+10)+32
#guard (prepare [] noSlot).cost == 191

example : answer x 0 = true := by decide
example : answer x 1 = false := by decide

example (r : Fin 2) :
    answer x r = true ↔ ∃ v, CNF.Holds f v ∧ ∀ t : Fin 2,
      v (slot false t) = decide (t.val < r.val) ∧
      v (slot true t) = (if t.val < r.val then answer x t else false) := by
  rw [x,prepare_out]
  exact answer_iff ..

example : (prepare f slot).cost ≤ 1000*(4+1)^2 :=
  prepare_bound f slot 4 (by decide) (by decide)

end ATL.Complexity.ATSSNSAT.Link.Tests
