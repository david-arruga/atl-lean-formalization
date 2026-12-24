import ATL.Encoding.ArrivalCommonRadixScale

namespace ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
variable (x : GameInput) (s : State x)

theorem advance :
    Advance.steps (x.rows s).menus (indexWidth x.states.val) ≤ 22*R x := by
  let d := (x.rows s).menus
  have h := Feed.cost d 1 (by decide)
  rw [Nat.one_mul, Nat.mul_assoc] at h
  obtain ⟨k,_,m,_,le,_⟩ := Measure.scale x
  have f : entries d ≤ B x := Nat.le_trans (GameBounds.local_entries x s) m
  have p := Nat.mul_le_mul (players x) f
  have g := Nat.mul_le_mul f (sourceWidth x)
  rw [Nat.mul_comm (B x) (A x)] at g
  have := (scales x).2.1
  change Advance.steps d _ ≤ _
  rw [Advance.steps,Nat.mul_add (entries d),Nat.mul_left_comm (entries d) 2,
    Nat.mul_comm (entries d) 3]
  unfold R at *
  unfold B at *
  omega

theorem row (r : Nat) (hr : r ≤ B x) :
    Driver.rowTime (x.rows s) (Direct.base x s) x.game.copies.length r ≤
      270*R x + (2*x.players.val+degree x s)*(220*B x) +
      ((RadixRow.commands x s).flatMap RadixRow.code).length := by
  have f := rowFits x s
  have p : x.atoms.val ≤ B x := by unfold B Measure.units; omega
  have k := f.players
  have w := f.width
  have b := f.offset
  have g := program f _ p
  have h := advance x s
  have t := (Measure.widths x).1
  have a := (Measure.scale x).2.2.2.2.1
  have := f.positive
  have := (scales x).2.1
  rw [Driver.rowTime,Driver.packTime,Driver.unpackTime,Driver.commands,Source.stream]
  unfold degree B at *
  omega

theorem directory (l : List (State x)) (h : l.length ≤ B x) :
    Driver.elapsed x l ≤ l.length * (270*R x) +
      (2*(l.length*x.players.val) + (l.map (degree x)).sum)*(220*B x) + (Driver.stream x l).length := by
  induction l with
  | nil => simp [Driver.elapsed,Driver.stream]
  | cons s l ih =>
    rw [List.length_cons] at h
    have e := row x s l.length (by omega)
    have g := ih (by omega)
    rw [Driver.elapsed,List.length_cons,Nat.succ_mul,Driver.stream,List.flatMap_cons,
      List.flatMap_append,List.length_append,List.map_cons,List.sum_cons,
      Nat.succ_mul l.length,Nat.mul_add 2]
    simp only [Nat.add_mul]
    simp only [Nat.add_mul] at g e
    unfold Driver.stream at g
    omega

theorem driver : Driver.steps x ≤ 710*U x + 2*(Driver.output x).length + 2 := by
  have h : (Driver.states x).length ≤ B x := by
    rw [Driver.states,List.length_finRange]
    exact (Measure.scale x).2.1
  have e := directory x _ h
  have a := Nat.mul_le_mul_right (270*R x) h
  rw [Nat.mul_left_comm (B x) 270,← U] at a
  have t : ((Driver.states x).map (degree x)).sum = x.game.transitionCount :=
    (GameBounds.count_eq x).symm
  have p := Nat.mul_le_mul_left x.states.val (players x)
  have m := Nat.le_mul_of_pos_right x.game.transitionCount
    (Nat.lt_of_lt_of_le x.players.property (players x))
  have r := Nat.mul_le_mul_right (A x) (show x.states.val+x.game.transitionCount ≤ B x by
    unfold B Measure.units; omega)
  rw [Nat.add_mul,Nat.mul_comm (B x),← R] at r
  have z : 2*((Driver.states x).length*x.players.val)+((Driver.states x).map (degree x)).sum ≤
      2*R x := by
    rw [t,Driver.states,List.length_finRange]
    omega
  have b := Nat.mul_le_mul_right (220*B x) z
  rw [Nat.mul_mul_mul_comm 2 (R x),Nat.mul_comm (R x),← U] at b
  rw [Driver.steps,Driver.output]
  omega

end ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
