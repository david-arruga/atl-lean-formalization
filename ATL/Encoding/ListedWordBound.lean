import ATL.Encoding.ListedMeter

/-! Uniform event bounds for the executable binary translation.
All parameters on the right are functions of the raw input length. -/
namespace ATL.Encoding.Listed.Wire

def profileLimit (B : Nat) := B * ((B+1) * 2^B)
def scanLimit (B : Nat) := B * (2^B * (B+B+1 + (B*(B+2*B+2)+1)))
def rowLimit (B : Nat) := B * (B + (B+B) + 2^B * B)

def budget (B : Nat) : Meter :=
  ⟨B+1, B+1, 2*B, 2*B, profileLimit B, scanLimit B, rowLimit B, B+rowLimit B⟩

structure Within (m : Meter) (B : Nat) : Prop where
  fields : m.fields ≤ B+1
  suffixCells : m.suffixCells ≤ B+1
  directories : m.directories ≤ 2*B
  menuVisits : m.menuVisits ≤ 2*B
  profileCells : m.profileCells ≤ profileLimit B
  inspections : m.inspections ≤ scanLimit B
  rowBits : m.rowBits ≤ rowLimit B
  outputBits : m.outputBits ≤ B + rowLimit B

theorem Within.total {m : Meter} {B : Nat} (h : Within m B) :
    m.total ≤ (budget B).total := by
  obtain ⟨a,b,c,d,e,f,g,i⟩ := h
  simp only [Meter.total, budget]
  omega

variable {x : Source} {B : Nat}

theorem Fits.profiles (h : Fits x B) : x.profileCells ≤ profileLimit B :=
  Nat.le_trans x.profile_bound
    (Nat.mul_le_mul h.states (Nat.mul_le_mul (Nat.add_le_add_right h.players 1)
      (Nat.pow_le_pow_right (by decide) h.menus)))

theorem Fits.scans (h : Fits x B) : x.inspections ≤ scanLimit B := by
  apply Nat.le_trans x.inspection_bound
  apply Nat.mul_le_mul h.states
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h.menus)
  apply Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h.menus h.players) 1)
  apply Nat.add_le_add_right
  exact Nat.mul_le_mul h.states (Nat.add_le_add_right
    (Nat.add_le_add h.memberships (Nat.mul_le_mul_left 2 h.players)) 2)

theorem Fits.rows (h : Fits x B) :
    x.total (fun s => (x.rows s).run.bits.length) ≤ rowLimit B := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ h.states)
  apply x.total_le
  intro s
  apply Nat.le_trans (x.rows s).run_length_le
  have menu := Nat.le_trans (x.local_choices s) h.menus
  exact Nat.add_le_add (Nat.add_le_add h.atoms (Nat.add_le_add menu h.players))
    (Nat.mul_le_mul (Nat.le_trans (entries_bound _) (Nat.pow_le_pow_right (by decide) menu)) h.width)

theorem Fits.output (h : Fits x B) : (run (encode x)).width ≤ B + rowLimit B := by
  rw [run_encode]
  cases e : x.compile with
  | none => exact Nat.zero_le _
  | some v =>
    apply Nat.le_trans (x.output_bound e)
    exact Nat.add_le_add h.framing (Nat.mul_le_mul h.states
      (Nat.add_le_add (Nat.add_le_add h.atoms (Nat.add_le_add h.memberships h.players))
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h.memberships) h.width)))

theorem suffix_bound (w : Word) : (execute w).2.suffixCells ≤ w.length + 1 := by
  unfold execute
  dsimp only
  cases h : (frame.run w).1 with
  | none => exact Nat.zero_le _
  | some a =>
    obtain ⟨g,u⟩ := a
    have le : u.length ≤ w.length := by
      rw [(frame.exactRead ..).mp h, List.length_append]
      omega
    dsimp only
    split <;> exact Nat.add_le_add_right le 1

theorem encoded_bound (x : Source) : Within (execute (encode x)).2 (encode x).length := by
  have h := fits x
  constructor
  · rw [fields_eq]; exact attempts _
  · exact suffix_bound _
  · rw [process_on]
    change x.states.val * (x.players.val+1) ≤ _
    rw [Nat.mul_add, Nat.mul_one]
    have := h.directory
    have := h.states
    omega
  · rw [menu_total]
    have := h.directory
    have := h.menus
    omega
  · rw [profile_total]; exact h.profiles
  · rw [inspection_total]; exact h.scans
  · rw [row_total]; exact h.rows
  · rw [output_eq]; exact h.output

/-- A structural failure cannot start profile generation or emission. -/
theorem malformed_cost {w : Word} (bad : decode w = none) :
    (execute w).2.total ≤ 2*(w.length+1) := by
  have hf := attempts w
  rw [← fields_eq] at hf
  have hs := suffix_bound w
  have no := (malformed_iff w).mpr bad
  unfold execute at hf hs ⊢
  unfold run at no
  dsimp only at hf hs ⊢
  cases h : (frame.run w).1 with
  | none =>
    rw [h] at hf
    simp only [Meter.total] at hf ⊢
    omega
  | some a =>
    obtain ⟨g,u⟩ := a
    rw [h] at hf hs no
    dsimp only at hf hs no ⊢
    split at no
    · split at no <;> contradiction
    · rename_i hn
      simp only [if_neg hn, Meter.total] at hf hs ⊢
      omega

theorem all_words (w : Word) :
    (execute w).2.total ≤ (budget w.length).total := by
  cases h : decode w with
  | none =>
    apply Nat.le_trans (malformed_cost h)
    simp only [Meter.total, budget]
    omega
  | some x =>
    rw [(decode_iff ..).mp h]
    exact (encoded_bound x).total

end ATL.Encoding.Listed.Wire
