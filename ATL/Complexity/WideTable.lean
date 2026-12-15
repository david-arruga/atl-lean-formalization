import ATL.Complexity.WideCycle

/-! Enter from an ordinary input word, run the counter on all
successors and remove all boundary cells before returning. -/
namespace ATL.Complexity.WideTable
open Encoding Block Skip DecisionSeq TapeReader AlphabetLift FieldGap FrameEntry
open MenuLayout MenuCall MenuStream

abbrev machine := follow (follow (extend 5 MenuFrame.machine) WideCycle.machine)
  (extend 5 FrameExit.machine)

variable (k p q : Positive) (g : Word)

def cost (n : Nat) := MenuFrame.cost n + (n+1)*WideCycle.cost n + (7*n+14)

theorem lead : ∃ t, headers k p q ++ g = positive.bits k ++ t :=
  ⟨_,List.append_assoc ..⟩

theorem read (d : Menus k.val) (w : Word) :
    let a := headers k p q ++ g
    let s := a ++ (bits d ++ w)
    Reads machine s a.length (RowScan.successors q.val (entries d) w) (cost s.length) := by
  let a := headers k p q ++ g
  let s := a ++ (bits d ++ w)
  obtain ⟨t,le,p0⟩ := MenuFrame.accept (lead k p q g) d w
  have x := AlphabetLift.call 5 p0
  rw [AlphabetLift.initial] at x
  have z := WideCycle.run k p q g d (ds := fresh d) (layout d).1 [] w (w.length+1)
    (Nat.lt_succ_of_le (Nat.div_le_self ..))
  change WideCycle.Runs k a d (fresh d) [] w (MenuStream.read q.val d w)
    ((w.length+1)*WideCycle.cost s.length) at z
  rw [agrees] at z
  obtain ⟨u,lu,j,v,y,post⟩ := z
  rw [List.nil_append,show BitSlot.window w w = WidthReturn.suffixCells w by simp [BitSlot.window]] at y
  have both := pass x y
  have room : (bits d).length+w.length ≤ s.length := by simp [s]
  have bound := Nat.add_le_add le (Nat.le_trans lu (Nat.mul_le_mul_right (WideCycle.cost s.length)
    (show w.length+1 ≤ s.length+1 by omega)))
  dsimp only
  cases e : RowScan.successors q.val (entries d) w with
  | none =>
    rw [e] at both
    exact ⟨_,Nat.le_trans bound (Nat.le_add_right ..),j,v,fail _ both⟩
  | some r =>
    obtain ⟨rfl,rfl⟩ := post r e
    rw [e] at both
    obtain ⟨f,eq⟩ := (RowScan.successors_iff ..).mp e
    subst w
    let b := (tableBlock q.val d).bits f
    have fin := AlphabetLift.call 5 (FrameExit.exit a d b r (FrameExit.nonempty q.val d f))
    rw [AlphabetLift.initial] at fin
    have call := pass both fin
    have l := FrameExit.bound (bits d).length b.length r.length
    rw [List.length_append,← Nat.add_assoc] at room
    have lt := Nat.add_le_add bound (Nat.le_trans l (Nat.add_le_add_right
      (Nat.mul_le_mul_left 7 room) 14))
    let u0 := a ++ (bits d ++ b)
    have len : u0.length = a.length+(bits d).length+b.length := by simp [u0,Nat.add_assoc]
    rw [← len] at call
    exact TapeReader.success (u := u0) (by simp [u0,b,a]) (by simp [u0,a]) lt call

theorem menu (w : Word) :
    let a := headers k p q ++ g
    Reads machine (a ++ w) a.length (RowReader.body k.val q.val w) (cost (a ++ w).length) := by
  unfold RowReader.body
  cases e : (positive.seq k.val).read w with
  | none =>
    have bad : RowFields.menus k.val w = none := by
      apply Option.eq_none_iff_forall_not_mem.mpr
      intro r h
      obtain ⟨d,rfl⟩ := (RowFields.menus_iff ..).mp h
      rw [roundTrip] at e
      contradiction
    obtain ⟨t,le,j,v,x⟩ := MenuFrame.reject (lead k p q g) bad
    have y := AlphabetLift.call 5 x
    rw [AlphabetLift.initial] at y
    exact ⟨t,by unfold cost; omega,_,_,fail _ (fail _ y)⟩
  | some t =>
    obtain ⟨d,s⟩ := t
    rw [((positive.seq k.val).exactRead ..).mp e]
    exact read k p q g d s

end ATL.Complexity.WideTable
