import ATL.Encoding.ArrivalCommonOnline

/-! Exact bit balance between the intermediate and compact words.
There is one extra list terminator per row, two saved delimiters per
local reference and one saved block per eliminated membership. -/
namespace ATL.Encoding.Listed.Forward.Common.Savings
open Wire

theorem choices_eq (x : GameInput) (s : State x) :
    choices (row x s).menus = inlineCount (entry x s) + refs (entry x s) := by
  unfold choices inlineCount refs
  generalize List.finRange x.players.val = as
  induction as with
  | nil => rfl
  | cons a as ih =>
    have e : ((row x s).menus a).val = ((entry x s).slots a).length +
        (if (entry x s).slots a = [] then 1 else 0) := by
      by_cases h : x.game.moveCount s a = 1
      · rw [arity,h,(slot_empty x s a).mpr h]; rfl
      · rw [if_neg (mt (slot_empty x s a).mp h),entry,slot,if_neg h,Nat.add_zero]
        rfl
    simp only [List.map_cons,List.sum_cons,ih,e]
    omega

theorem dict (g : Bare.Game) :
    let d := compact g
    Writer.dictBits (Bare.table g) =
      d.keys.val*(d.atoms.val+d.players.val) + 2*(proposals d+localRefs d) +
        (Bare.attach g).game.sharedCount*(1+indexWidth d.states.val) := by
  intro d
  let x := Bare.attach g
  let c := Wire.row x.players.val x.atoms.val x.game.copies.length x.atoms.property
  have aux (ss : List (State x)) :
      (ss.flatMap fun s => c.bits (row x s)).length =
        ss.length*(x.atoms.val+x.players.val) +
        2*((ss.map fun s => inlineCount (entry x s)).sum + (ss.map fun s => refs (entry x s)).sum) +
        (ss.map fun s => (x.game.memberships s).length).sum*(1+indexWidth x.game.copies.length) := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      unfold c
      rw [Wire.row_length,choices_eq,weight,List.length_cons,Nat.succ_mul]
      simp only [List.map_cons,List.sum_cons,Nat.add_mul]
      omega
  have e := aux (List.finRange _)
  rw [List.length_finRange] at e
  exact e

theorem balance (g : Bare.Game) :
    let d := compact g
    let B := 1 + indexWidth d.states.val
    (Bare.encode (Bare.table g)).length + g.states.val + memberships d*B =
      (encode d).length + 2*localRefs d + (Bare.attach g).game.sharedCount*B := by
  intro d B
  rw [Writer.length,dict,Common.length]
  change d.players.val + d.atoms.val + d.states.val + d.keys.val + 4 +
    indexWidth d.states.val + d.states.val * indexWidth d.keys.val +
    (d.keys.val*(d.atoms.val+d.players.val) + 2*(proposals d+localRefs d) +
      (Bare.attach g).game.sharedCount*B) + d.keys.val + memberships d*B = _
  rw [show d.atoms.val+1+d.players.val = d.atoms.val+d.players.val+1 by omega,Nat.mul_succ]
  unfold B d
  omega

end ATL.Encoding.Listed.Forward.Common.Savings
