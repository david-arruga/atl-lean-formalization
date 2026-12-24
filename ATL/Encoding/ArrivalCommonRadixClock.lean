import ATL.Encoding.ArrivalCommonRadixDirectoryCost

namespace ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
variable (x : GameInput)

theorem rows (l : List (State x)) :
    bill (l.flatMap (RadixRow.commands x)) ≤
      l.length*(21*B x) + (l.map (degree x)).sum*(2*allowance x) := by
  induction l with
  | nil => simp [bill]
  | cons s l ih =>
    rw [List.flatMap_cons,append,List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,
      Nat.add_mul]
    have := rowCost x s
    omega

theorem batch :
    bill (Source.allRows x) ≤ 691*(B x)^3 := by
  have g := rows x (List.finRange x.states.val)
  rw [List.length_finRange,show ((List.finRange x.states.val).map (degree x)).sum =
    x.game.transitionCount from (GameBounds.count_eq x).symm] at g
  obtain ⟨_,q,m,_,_,le⟩ := Measure.scale x
  have a := Nat.mul_le_mul_right (21*B x) q
  have b := Nat.mul_le_mul_right (2*allowance x) m
  unfold allowance B at *
  rw [Nat.mul_left_comm (Measure.units x) 21,← Nat.pow_two] at a
  rw [Nat.mul_left_comm (Measure.units x) 2,Nat.mul_left_comm (Measure.units x) 335,Nat.mul_comm (Measure.units x)
    ((Measure.units x)^2),← Nat.pow_succ,show Nat.succ 2 = 3 by rfl] at b
  rw [Source.allRows]
  omega

theorem combined :
    Driver.steps x + RadixRow.steps (Source.allRows x) ≤ 1401*(B x)^3 + 4 := by
  have e := account (Source.allRows x)
  have f : (Source.allRows x).flatMap RadixRow.code = Driver.output x := rfl
  rw [f] at e
  have := batch x
  have := driver x
  omega

theorem prepare :
    Compiler.setup x ≤ 131*(B x)^3 := by
  have h := Measure.setup x
  have g : Compiler.setup x ≤ Engine.setup x := by
    rw [Compiler.setup,Engine.setup,Engine.remaining]
    omega
  obtain ⟨k,_,_,_,a,b⟩ := Measure.scale x
  unfold B
  omega

variable (g : Bare.Game)

end ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
