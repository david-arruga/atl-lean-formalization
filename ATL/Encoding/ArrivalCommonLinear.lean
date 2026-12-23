import ATL.Encoding.ArrivalCommonPhysical

/-! A linear physical bound in the ordinary dictionary length, on the
prepared input of Scanner.boot. No work on the prefix is counted here. -/
namespace ATL.Encoding.Listed.Forward.Common.Scanner
variable {k p u : Nat}

theorem menu_length (m : List (List (Fin u))) :
    (menu m).length = m.length + 1 + (body m).length := by
  change (putHeader m.length [] ++ body m).length = _
  rw [List.length_append,putHeader_length]; simp

theorem proposal_le (xs : List (Fin u)) :
    proposalCost (indexWidth u) xs.length ≤ 4 * (proposal xs).length := by
  rw [proposal,Wire.proposal_length,proposalCost,Nat.mul_add xs.length,
    Nat.mul_add xs.length,← Nat.mul_assoc,Nat.mul_comm xs.length 2,Nat.mul_assoc]
  omega

theorem body_le (m : List (List (Fin u))) :
    bodyCost (indexWidth u) m ≤ 4 * (body m).length + 1 := by
  induction m with
  | nil => simp [bodyCost,body]
  | cons x m ih =>
    have := proposal_le x
    rw [show body (x::m) = proposal x ++ body m by rfl,List.length_append,
      bodyCost,List.map_cons,List.sum_cons,Nat.add_assoc,← bodyCost]
    omega

theorem menu_le (m : List (List (Fin u))) :
    menuCost (indexWidth u) m + 1 ≤ 4 * (menu m).length := by
  have := body_le m
  rw [menuCost,menu_length]; omega

variable (r : Row k p u)

theorem seek_le (as : List (Fin k)) :
    seekCost r as ≤ 5 * (menus r as).length + 1 := by
  induction as with
  | nil => simp [seekCost,menus]
  | cons i is ih =>
    have := menu_le (r.moves i)
    rw [seekCost,show menus r (i::is) = menu (r.moves i) ++ menus r is by rfl,
      List.length_append]
    split <;> omega

theorem slots_le (as : List (Fin k)) :
    slotCost r as ≤ 4 * (menus r as).length + 1 := by
  induction as with
  | nil => simp [slotCost,menus]
  | cons i is ih =>
    have := menu_le (r.moves i)
    rw [slotCost,List.map_cons,List.sum_cons,Nat.add_assoc,← slotCost,
      show menus r (i::is) = menu (r.moves i) ++ menus r is by rfl,List.length_append]
    omega

theorem slot_length_le (i : Fin k) :
    (menu ((pack r).slots i)).length ≤ (menu (r.moves i)).length := by
  rw [← emit_slot,emit]
  split <;> simp [menu_length] <;> omega

theorem shorter (as : List (Fin k)) : (slots r as).length ≤ (menus r as).length := by
  induction as with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    simp only [slots,menus,List.flatMap_cons,List.length_append] at *
    exact Nat.add_le_add (slot_length_le r i) ih

theorem shared_le (as : List (Fin k)) :
    (commonBits r as).length + (slots r as).length ≤ (menus r as).length + 1 := by
  induction as with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    rw [show slots r (i::is) = menu ((pack r).slots i) ++ slots r is by rfl,
      show menus r (i::is) = menu (r.moves i) ++ menus r is by rfl,
      List.length_append,List.length_append]
    by_cases hit : (r.moves i).length = 1
    · have c : commonBits r (i::is) = body (r.moves i) := by
        simp [commonBits,hit,singleton_body r i hit]
      have := shorter r is
      rw [c,← emit_slot,emit,if_pos hit,menu_length]
      change (body (r.moves i)).length + (1 + _) ≤ _
      omega
    · have c : commonBits r (i::is) = commonBits r is := by simp [commonBits,hit]
      have := slot_length_le r i
      rw [c]
      omega

theorem compact_le : (compact r).length ≤ (ordinary r).length + 1 := by
  have := shared_le r (List.finRange k)
  simp only [ordinary,compact,front,List.length_append]
  omega

theorem row_le : rowTime r ≤ 10 * (ordinary r).length + 12 := by
  have := seek_le r (List.finRange k)
  have := slots_le r (List.finRange k)
  have := compact_le r
  have len : (ordinary r).length = p + (menus r (List.finRange k)).length := by
    simp [ordinary]
  unfold rowTime searchTime slotTime labelCost returnCost
  omega

theorem linear (rs : List (Row k p u)) :
    ticks rs ≤ 20 * (rs.flatMap ordinary).length + 24 * rs.length + 2 := by
  induction rs with
  | nil => simp [ticks,time]
  | cons x xs ih =>
    have := row_le x
    simp only [ticks,time,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,
      List.length_cons] at *
    omega

end ATL.Encoding.Listed.Forward.Common.Scanner
