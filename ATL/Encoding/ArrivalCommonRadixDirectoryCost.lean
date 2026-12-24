import ATL.Encoding.ArrivalCommonRadixRequestCost

namespace ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
open RadixRow
variable (x : GameInput) (s : State x) (a : Player x)
def allowance := 335*(B x)^2

theorem append (c d : List Command) : bill (c++d) = bill c + bill d := by
  simp [bill]

theorem literalCost (w : Word) : bill (literal w) = 7*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change 7+bill (literal w) = _
    rw [ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem commonCost : bill (RadixRow.shared x s) ≤ allowance x := by
  unfold RadixRow.shared
  cases choose x s with
  | none =>
    change 7 ≤ 335*(B x)^2
    have := (rowFits x s).positive
    have le : B x ≤ (B x)^2 := (Measure.scale x).2.2.2.2.1
    omega
  | some a =>
    simp only [bill,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact cellCost x s a ⟨0,x.game.moves_pos s a⟩

theorem actions (l : List (Act x s a)) :
    bill (l.map fun i => .cell (request x s a i)) ≤ l.length * allowance x := by
  induction l with
  | nil => simp [bill]
  | cons i l ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,List.map_cons]
    exact Nat.add_le_add (cellCost x s a i) ih

/-- Only genuinely inline menus need per-action multiplication.
The additive form cancels one factor per player before summation. -/
theorem menuCost :
    bill (RadixRow.menu x s a) + 2*allowance x ≤
      7*((x.rows s).menus a).val + 7 + ((x.rows s).menus a).val*(2*allowance x) := by
  let m := x.game.moveCount s a
  change _ ≤ 7*m+7+m*(2*allowance x)
  rw [RadixRow.menu]
  split
  · rename_i h
    change m = 1 at h
    rw [h,Nat.one_mul]
    change 7 + 2*allowance x ≤ _
    omega
  · rename_i h
    have p : 0 < m := x.game.moves_pos s a
    change m ≠ 1 at h
    have e := Nat.mul_le_mul_right (allowance x) (show 2 ≤ m by omega)
    have f := actions x s a (List.finRange m)
    rw [List.length_finRange] at f
    rw [append,literalCost,putHeader_length,List.length_nil,Nat.mul_left_comm m 2]
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left f _) _) ?_
    unfold m at *
    omega

theorem menusCost (l : List (Player x)) :
    let n := (l.map fun a => ((x.rows s).menus a).val).sum
    bill (l.flatMap (RadixRow.menu x s)) + l.length*(2*allowance x) ≤
      7*n + 7*l.length + n*(2*allowance x) := by
  induction l with
  | nil => simp [bill]
  | cons a l ih =>
    dsimp only at ih ⊢
    rw [List.flatMap_cons,append,List.length_cons,Nat.succ_mul,List.map_cons,
      List.sum_cons,Nat.add_mul]
    have := menuCost x s a
    omega

theorem rowCost :
    bill (RadixRow.commands x s) ≤ 21*B x + degree x s*(2*allowance x) := by
  let d := (x.rows s).menus
  have h := menusCost x s (List.finRange x.players.val)
  dsimp only at h
  rw [List.length_finRange] at h
  change _ ≤ 7*choices d + 7*x.players.val + choices d*(2*allowance x) at h
  have e := Nat.mul_le_mul_right (2*allowance x) (Measure.arities d)
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mul] at e
  have k := (rowFits x s).players
  have c : choices d ≤ B x := Measure.localChoices x s
  have p : x.atoms.val ≤ B x := by unfold B Measure.units; omega
  have g := commonCost x s
  rw [RadixRow.commands,append,append,literalCost,Vector.length_toList]
  change _ ≤ 21*B x + entries d*(2*allowance x)
  omega

end ATL.Encoding.Listed.Forward.Common.Restricted.DirectCost
