import ATL.Encoding.ArrivalCommonRadixSweep

namespace ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
variable (x : GameInput) (s : State x)

theorem advance :
    Advance.steps (x.rows s).menus (indexWidth x.states.val) ≤ 22*(B x)^2 := by
  let d := (x.rows s).menus
  have h := Feed.cost d 1 (by decide)
  rw [Nat.one_mul, Nat.mul_assoc] at h
  obtain ⟨k,_,m,_,le,_⟩ := Measure.scale x
  have f : entries d ≤ B x := Nat.le_trans (GameBounds.local_entries x s) m
  have p := Nat.mul_le_mul (Nat.le_trans (Nat.le_succ _) k) f
  have g := Nat.mul_le_mul f (Measure.widths x).1
  change Advance.steps d _ ≤ _
  rw [Advance.steps,Nat.mul_add (entries d),Nat.mul_left_comm (entries d) 2,
    Nat.mul_comm (entries d) 3]
  unfold B at *
  rw [← Nat.pow_two] at p g
  omega

theorem row (r : Nat) (hr : r ≤ B x) :
    Driver.rowTime (x.rows s) (Direct.base x s) x.game.copies.length r ≤
      710*(B x)^2 + ((RadixRow.commands x s).flatMap RadixRow.code).length := by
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
  rw [Driver.rowTime,Driver.packTime,Driver.unpackTime,Driver.commands,Source.stream]
  unfold B at *
  omega

theorem directory (l : List (State x)) (h : l.length ≤ B x) :
    Driver.elapsed x l ≤ l.length * (710*(B x)^2) + (Driver.stream x l).length := by
  induction l with
  | nil => simp [Driver.elapsed,Driver.stream]
  | cons s l ih =>
    rw [List.length_cons] at h
    have e := row x s l.length (by omega)
    have g := ih (by omega)
    rw [Driver.elapsed,List.length_cons,Nat.succ_mul,Driver.stream,List.flatMap_cons,
      List.flatMap_append,List.length_append]
    unfold Driver.stream at g
    omega

theorem driver : Driver.steps x ≤ 710*(B x)^3 + 2*(Driver.output x).length + 2 := by
  have h : (Driver.states x).length ≤ B x := by
    rw [Driver.states,List.length_finRange]
    exact (Measure.scale x).2.1
  have e := directory x _ h
  have g := Nat.mul_le_mul_right (710*(B x)^2) h
  rw [Nat.mul_left_comm (B x) 710,Nat.mul_comm (B x) ((B x)^2),← Nat.pow_succ,show Nat.succ 2 = 3 by rfl] at g
  rw [Driver.steps,Driver.output]
  omega

end ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
