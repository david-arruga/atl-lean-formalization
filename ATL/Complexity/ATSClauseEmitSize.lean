import ATL.Complexity.ATSClauseEmit

/-! MC-011. The repeated singleton menus on the looping states
contribute to the binary output length. In the indexed model the
emitter takes linear time in the size of this specific encoding. -/
namespace ATL.Complexity.ATSClauses.Emit
open Encoding
variable {m n : Nat} (x : Instance m n)

theorem choices (s : S n) :
    Listed.choices ((numbered x).rows s).menus = n+2*m := by
  let f (a : Player m) := (actions n a).length
  have reindex : ((List.finRange (players m).length).map fun i => f (name i)) =
      (players m).map f := by
    have := congrArg (List.map f) (players_order m)
    simpa only [List.map_map,Function.comp_def] using this.symm
  have rowCount : Listed.choices ((numbered x).rows s).menus =
      ((players m).map f).sum := by
    rw [← reindex]
    simp only [numbered,Listed.choices,Listed.Row.menus,row,List.length_map,f]
  rw [rowCount,players,List.map_cons,List.sum_cons,List.map_map]
  have first : f none = n := by
    change (List.finRange n).length = n
    exact List.length_finRange
  have all : f ∘ some = fun _ => 2 := rfl
  rw [first,all,List.map_const',List.length_finRange,List.sum_replicate_nat,Nat.mul_comm m]

theorem menu_total :
    (numbered x).menuEntries = (8*n+1)*(n+2*m) := by
  unfold Listed.Source.menuEntries Listed.Source.total
  have k (s : Fin (numbered x).states.val) :
      Listed.choices ((numbered x).rows s).menus = n+2*m := choices x s
  simp only [k,List.map_const',List.length_finRange,List.sum_replicate_nat]
  change (states n).length * _ = _
  rw [states_length]

theorem binary_floor :
    (8*n+1)*(n+2*m)*indexWidth (8*n+1) ≤ (Listed.Wire.encode (numbered x)).length := by
  have b := (numbered x).menu_bound (legal x)
  rw [menu_total] at b
  have s : (numbered x).states.val = 8*n+1 := states_length n
  have w : indexWidth (8*n+1) ≤ 1 + indexWidth (numbered x).states.val := by rw [s]; omega
  rw [Listed.Wire.length]
  exact Nat.le_trans (Nat.mul_le_mul b w) (Nat.le_add_left ..)

theorem write_linear : (write x).cost ≤ 18100 * (write x).out.length := by
  have pos := x.positive
  have d := indexWidth_pos (8*n+1)
  have size := binary_floor x
  have r : rate n ≤ 1120*indexWidth (8*n+1) := by unfold rate; omega
  have e : m+n+1 ≤ 2*(n+2*m) := by omega
  have major : (m+n+1)*(8*n+1)*rate n ≤
      (2*1120)*((8*n+1)*(n+2*m)*indexWidth (8*n+1)) := by
    refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ e) r) ?_
    apply Nat.le_of_eq
    ac_rfl
  have a : 1 ≤ n+2*m := by omega
  have q : 1 ≤ 8*n+1 := by omega
  have left := Nat.mul_le_mul (Nat.le_refl (8*n+1)) a
  have middle := Nat.mul_le_mul q (Nat.le_refl (n+2*m))
  have raw := Nat.mul_le_mul (Nat.le_refl ((8*n+1)*(n+2*m))) d
  have right := Nat.mul_le_mul (Nat.mul_le_mul q a) (Nat.le_refl (indexWidth (8*n+1)))
  simp only [Nat.one_mul,Nat.mul_one] at left middle raw right
  apply Nat.le_trans (write_charge x)
  rw [write_eq]
  omega

end ATL.Complexity.ATSClauses.Emit
