import ATL.Complexity.FreshSyntax

/-! Restore the ordinary initial tape after the three-header reader.
The dummy field occupies positions −2 and −1 throughout the scan. -/
namespace ATL.Complexity.FreshReset
open Encoding DecisionLink DecisionSeq TickPath SATPrefix
variable {n t : Nat} {b : Bool} {i j : Int} {s v : Tape 9}

theorem shift {M : Machine n 9} (h : Call M i s t b j v) :
    Call M (i-2) (fun u => s (u+2)) t b (j-2) (fun u => v (u+2)) := by
  obtain ⟨q,x,e⟩ := h
  exact ⟨q,TapeShift.translate 2 x,e⟩

def clear : Machine 3 9 where
  start := 0
  answer q := if q == 2 then some true else none
  transition q _ := ⟨if q == 0 then 1 else 2,.blank,.right⟩

theorem erase (w : Word) :
    Call clear (-2) (padded w) 2 true 0 (Machine.initialTape w) := by
  have eq : clear.tick (clear.tick ⟨0,-2,padded w⟩) =
      ⟨2,0,Machine.initialTape w⟩ := by
    change Config.mk (2 : Fin 3) 0 (fun i =>
      if i = -1 then Symbol.blank else if i = -2 then .blank else padded w i) = _
    congr 1
    funext i
    rw [cells]
    split
    · subst i; rfl
    split
    · subst i; rfl
    simp_all
  refine ⟨2,?_,rfl⟩
  rw [← eq]
  exact .cons rfl (.cons rfl (.refl _))

abbrev machine := follow SATIndex.rewind clear

theorem reset (w : Word) :
    Call machine w.length (padded w) (w.length+6) true 0 (Machine.initialTape w) := by
  have t := shift (SATIndex.reset (true :: false :: w))
  rw [List.length_cons,List.length_cons,show ((w.length+1+1 : Nat) : Int)-2 = w.length by omega] at t
  have q := pass t (erase w)
  exact q

end ATL.Complexity.FreshReset
