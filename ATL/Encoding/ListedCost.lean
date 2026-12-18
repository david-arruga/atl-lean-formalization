import ATL.Encoding.ListedRow

/-! Separate counts for listed-input inspections, enumerated profiles
and output bits. The event bounds do not assert a machine simulation. -/
namespace ATL.Encoding.Listed
variable {k p q : Nat}

def choices (d : Menus k) := ((List.finRange k).map fun a => (d a).val).sum

theorem entries_bound (d : Menus k) : entries d ≤ 2 ^ choices d := by
  induction k with
  | zero => exact Nat.one_le_two_pow
  | succ k ih =>
    have step : choices d = choices (tailMenus d) + (d 0).val := by
      simp [choices, List.finRange_succ, List.map_map, tailMenus, Function.comp_def, Nat.add_comm]
    rw [step, Nat.pow_add, entries]
    exact Nat.mul_le_mul (ih _) (Nat.le_of_lt Nat.lt_two_pow_self)

namespace Row
variable (r : Row k p q)

/-- Membership occurrences in the source row, including repetitions. -/
def weight := ((List.finRange k).map fun a => mass (r.moves a)).sum

theorem proposal_nonempty (ok : r.Valid) (a : Fin k) (i : Fin (r.menus a).val) :
    0 < ((r.moves a).get i).length := by
  let j : r.Profile := fun b =>
    if h : a = b then h ▸ i else ⟨0, r.positive b⟩
  obtain ⟨t, unique⟩ := ok j
  have yes := (unique t).mpr rfl a
  have eq : j a = i := by simp [j]
  rw [eq] at yes
  exact List.length_pos_of_mem yes

theorem choices_le (ok : r.Valid) : choices r.menus ≤ r.weight := by
  apply GameBounds.sum_mono
  intro a
  change (r.moves a).length ≤ mass (r.moves a)
  have every (x) (hx : x ∈ r.moves a) : 0 < x.length := by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
    exact r.proposal_nonempty ok a i
  generalize r.moves a = xs at every ⊢
  unfold mass
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hx := every x (by simp)
    have rest := ih (fun y mem => every y (by simp [mem]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem profiles_le (ok : r.Valid) : entries r.menus ≤ 2^r.weight :=
  Nat.le_trans (entries_bound _) (Nat.pow_le_pow_right (by decide) (r.choices_le ok))

theorem selected_mass (j : r.Profile) :
    mass (r.select j (List.finRange k)).1 ≤ r.weight := by
  rw [select_spec, mass, List.map_map]
  apply GameBounds.sum_mono
  intro a
  exact GameBounds.one_le_sum (r.moves a) List.length (List.get_mem _ (j a))

theorem select_bound (j : r.Profile) (as : List (Fin k)) :
    (r.select j as).2 ≤ (as.map fun a => (r.menus a).val).sum + as.length + 1 := by
  induction as with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    have lt := (j a).isLt
    rw [select, pick_spec _ (j a)]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Validity is not required for this per-profile bound. -/
def perProfile := choices r.menus + k + 1 + (q * (r.weight + 2*k + 2) + 1)

theorem evaluate_bound (j : r.Profile) : (r.evaluate j).2 ≤ r.perProfile := by
  have h := r.select_bound j (List.finRange k)
  rw [List.length_finRange] at h
  apply Nat.add_le_add h
  rw [resolve_cost]
  have len : (r.select j (List.finRange k)).1.length = k := by
    rw [select_spec, List.length_map, List.length_finRange]
  rw [len]
  have le := r.selected_mass j
  exact Nat.add_le_add_right (Nat.mul_le_mul_left q (by omega)) 1

theorem emit_bound (js : List r.Profile) :
    (r.emit js).inspections ≤ js.length * r.perProfile := by
  induction js with
  | nil => simp [emit]
  | cons j js ih =>
    have h := Nat.add_le_add (r.evaluate_bound j) ih
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, emit]
    cases (r.evaluate j).1 <;> exact h

theorem run_bound : r.run.inspections ≤ 2 ^ choices r.menus * r.perProfile := by
  have h := r.emit_bound (fullProfiles r.menus)
  rw [fullProfiles_length] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (entries_bound _))

theorem valid_bound (ok : r.Valid) :
    r.run.inspections ≤ 2^r.weight * (r.weight+k+1 + (q*(r.weight+2*k+2)+1)) := by
  apply Nat.le_trans r.run_bound
  have h := r.choices_le ok
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h)
  unfold perProfile
  omega

theorem bits_length (ok : r.Valid) (s : Fin q) :
    r.run.bits.length = p + (choices r.menus + k) + entries r.menus * indexWidth q := by
  rw [r.run_bits ok s, GameRow.bits_length]
  have aux (xs : List (Fin k)) :
      (xs.map (fun a => (r.menus a).val + 1)).sum =
        (xs.map (fun a => (r.menus a).val)).sum + xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  simp only [GameRow.size, compiled, aux, List.length_finRange, choices]

end Row
end ATL.Encoding.Listed
