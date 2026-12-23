import ATL.Encoding.ArrivalCommonFloor

/-! A slot that becomes a reference supplies its former payload to the
common field. The argument counts bits even when different singleton
menus disagree. We use exact recovery separately on arrival rows. -/
namespace ATL.Encoding.Listed.Forward.Common.Minimum
variable {k p u : Nat} (e : Entry k p u)

def saved (a : Fin k) :=
  if (e.slots a).length = 1 then mass (e.slots a) else 0

theorem slot_cost (a : Fin k) :
    let b := (pack (unpack e)).slots a
    b.length ≤ (e.slots a).length ∧ mass b + saved e a = mass (e.slots a) := by
  by_cases h : e.slots a = []
  · simp [pack,unpack,resolve,h,saved,mass]
  · simp only [pack,unpack,resolve,if_neg h,saved]
    split <;> simp [mass]

theorem target_cost :
    (pack (unpack e)).targets.length ≤ e.targets.length +
      ((List.finRange k).map (saved e)).sum := by
  simp only [pack]
  split
  · exact Nat.zero_le _
  · rename_i a ha
    unfold select at ha
    have found := List.find?_some ha
    have one : ((unpack e).moves a).length = 1 := beq_iff_eq.mp found
    have pay := GameBounds.one_le_sum (List.finRange k) (saved e) (List.mem_finRange a)
    by_cases h : e.slots a = []
    · simp [unpack,resolve,h]
    · simp only [unpack,resolve,if_neg h] at one
      rw [saved,if_pos one] at pay
      obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp one
      simp only [hv,mass,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero] at pay
      simpa [unpack,resolve,h,hv] using Nat.le_trans pay (Nat.le_add_left _ e.targets.length)

theorem stored_le : stored (pack (unpack e)) ≤ stored e := by
  have aux (l : List (Fin k)) :
      (l.map fun a => mass ((pack (unpack e)).slots a)).sum + (l.map (saved e)).sum =
      (l.map fun a => mass (e.slots a)).sum := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons]
      have h := (slot_cost e a).2
      omega
  unfold stored
  have := target_cost e
  have := aux (List.finRange k)
  omega

theorem bits_le (hp : 0 < p) :
    ((field k p u hp).bits (pack (unpack e))).length ≤
      ((field k p u hp).bits e).length := by
  have h : inlineCount (pack (unpack e)) ≤ inlineCount e :=
    GameBounds.sum_mono (List.finRange k) _ _ (fun a => (slot_cost e a).1)
  rw [entry_length,entry_length]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)
    (Nat.mul_le_mul_right _ (stored_le e))

end ATL.Encoding.Listed.Forward.Common.Minimum
