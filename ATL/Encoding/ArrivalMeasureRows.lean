import ATL.Encoding.ArrivalMeasureUnits

/-! Count the complete row segment. Menu fields include their terminators.
Transition fields use the source width, even on repeated destinations. -/
namespace ATL.Encoding.Listed.Forward.Measure
open Slices

def mass (x : GameInput) := ((List.finRange x.states.val).map fun s => (x.rows s).size).sum

theorem digits (d : Menus k) :
    ((List.finRange k).map fun i => (d i).val+1).sum = choices d+k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have g := ih (tailMenus d)
    simp only [choices,List.finRange_succ,List.map_cons,List.map_map,List.sum_cons,
      Function.comp_def,tailMenus] at g ⊢
    omega

theorem raw (x : GameInput) : ((parts x).flatMap Feed.raw).length = mass x := by
  have b := congrArg List.length (Feed.suffix x)
  rw [List.length_drop,List.length_append,encodeGame_length,putTree_length] at b
  unfold Feed.headerSize at b
  unfold mass
  simp only [List.length_nil] at b
  omega

theorem bound (x : GameInput) : mass x ≤ 4*(units x)^2 := by
  let B := units x
  have g (ss : List (State x)) :
      (ss.map fun s => (x.rows s).size).sum ≤
      ss.length*(3*B) + (ss.map fun s => entries (x.rows s).menus).sum*B := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      have c : choices (x.rows s).menus ≤ B := localChoices x s
      have z := Nat.mul_le_mul_left (entries (x.rows s).menus) (widths x).1
      have a : x.atoms.val + x.players.val ≤ B := by unfold B units; omega
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,List.map_cons,
        List.sum_cons,Nat.add_mul,GameRow.size,digits]
      unfold B at *
      omega
  have f := g (List.finRange x.states.val)
  rw [List.length_finRange,← GameBounds.count_eq,Nat.mul_left_comm x.states.val] at f
  obtain ⟨_,q,m,_⟩ := scale x
  have := Nat.mul_le_mul_right B q
  have := Nat.mul_le_mul_right B m
  unfold B at *
  unfold mass
  rw [Nat.pow_two]
  omega

end ATL.Encoding.Listed.Forward.Measure
