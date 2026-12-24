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
    bill (Source.allRows x) ≤ 691*U x := by
  have g := rows x (List.finRange x.states.val)
  rw [List.length_finRange,show ((List.finRange x.states.val).map (degree x)).sum =
    x.game.transitionCount from (GameBounds.count_eq x).symm] at g
  obtain ⟨_,q,m,_,_,le⟩ := Measure.scale x
  have a := Nat.mul_le_mul_right (21*B x) q
  have b := Nat.mul_le_mul_right (2*allowance x) m
  unfold allowance B at *
  have t := (scales x).2.2.1
  unfold B at t
  rw [Nat.mul_left_comm (Measure.units x) 21,← Nat.pow_two] at a
  rw [Nat.mul_left_comm (Measure.units x) 2,Nat.mul_left_comm (Measure.units x) 335,← U] at b
  rw [Source.allRows]
  omega

theorem combined :
    Driver.steps x + RadixRow.steps (Source.allRows x) ≤ 1401*U x + 4 := by
  have e := account (Source.allRows x)
  have f : (Source.allRows x).flatMap RadixRow.code = Driver.output x := rfl
  rw [f] at e
  have := batch x
  have := driver x
  omega

theorem census :
    Census.time x ≤ 91*U x := by
  have a := (Measure.scans x).1
  have c := Measure.bound x
  have q := (Measure.scale x).2.1
  have g : 11*x.players.val+8 ≤ 19*A x := by
    have := players x
    have := x.players.property
    omega
  have b := Nat.mul_le_mul g c
  rw [Nat.mul_mul_mul_comm,Nat.mul_comm (A x)] at b
  rw [Census.time,Census.price,Measure.raw,show (Slices.parts x).length = x.states.val by
    simp [Slices.parts]]
  have pos := (scales x).1
  have le := (Measure.scale x).2.2.2.2.1
  have h := (scales x).2.2.1
  rw [layout] at h ⊢
  unfold B at *
  omega

theorem prepare : Compiler.setup x ≤ 160*U x := by
  obtain ⟨_,q,_,u,l,_⟩ := Measure.scale x
  have a := Prime.width_le _ _ q
  have b := Prime.width_le _ _ u
  have c := census x
  have d := Measure.preamble x
  have f := (Measure.widths x).1
  have g : x.players.val+x.atoms.val+x.states.val ≤ Measure.units x := by
    unfold Measure.units; omega
  have pos := (scales x).1
  have h := (scales x).2.2.1
  unfold B at *
  unfold Compiler.setup Pilot.time Pilot.price
  omega

end ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
