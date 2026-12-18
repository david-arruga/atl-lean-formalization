import ATL.Encoding.ListedWordBound

/-! A single exponential in source bits for the recorded events. A separate
argument tightens the exponent for the number of joint profiles. -/
namespace ATL.Encoding.Listed.Wire

private theorem product {a b i j : Nat} (ha : a ≤ 2^i) (hb : b ≤ 2^j) :
    a*b ≤ 2^(i+j) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul ha hb

private theorem widen {a i j : Nat} (h : a ≤ 2^i) (le : i ≤ j) :
    a ≤ 2^j := Nat.le_trans h (Nat.pow_le_pow_right (by decide) le)

private theorem add {a b i : Nat} (ha : a ≤ 2^i) (hb : b ≤ 2^i) :
    a+b ≤ 2^(i+1) := by
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.add_le_add ha hb

theorem profile_power (B : Nat) : profileLimit B ≤ 2^(3*B) := by
  have h : B+1 ≤ 2^B := Nat.lt_two_pow_self
  exact widen (product (Nat.le_of_lt Nat.lt_two_pow_self)
    (product h (Nat.le_refl (2^B)))) (by omega)

theorem row_power (B : Nat) : rowLimit B ≤ 2^(3*B+3) := by
  have h : B ≤ 2^B := Nat.le_of_lt Nat.lt_two_pow_self
  have a : B+(B+B) ≤ 2^(2*B+2) :=
    widen (add (widen h (Nat.le_succ B)) (add h h)) (by omega)
  exact widen (product h (add a (widen (product (Nat.le_refl (2^B)) h) (by omega)))) (by omega)

theorem scan_power (B : Nat) : scanLimit B ≤ 2^(4*B+3) := by
  have h : B ≤ 2^B := Nat.le_of_lt Nat.lt_two_pow_self
  have hs : B+1 ≤ 2^B := Nat.lt_two_pow_self
  have low : B+2*B+2 ≤ 2^(B+2) := by
    rw [Nat.pow_add]; omega
  have high : B*(B+2*B+2) ≤ 2^(2*B+2) := widen (product h low) (by omega)
  have tail : B+B+1 + (B*(B+2*B+2)+1) ≤ 2^(2*B+3) := by
    have le := widen hs (show B ≤ 2*B by omega)
    rw [Nat.pow_add 2 (2*B) 2] at high
    rw [Nat.pow_add 2 (2*B) 3]
    omega
  exact widen (product h (product (Nat.le_refl (2^B)) tail)) (by omega)

theorem budget_power (B : Nat) : (budget B).total ≤ 2^(4*B+6) := by
  have a := widen (profile_power B) (show 3*B ≤ 4*B by omega)
  have b := widen (row_power B) (show 3*B+3 ≤ 4*B+3 by omega)
  have c := scan_power B
  have d := widen (show B+1 ≤ 2^B from Nat.lt_two_pow_self) (show B ≤ 4*B by omega)
  rw [Nat.pow_add 2 (4*B) 3] at b c
  simp only [Meter.total, budget]
  rw [Nat.pow_add 2 (4*B) 6]
  omega

theorem exponential (w : Word) : (execute w).2.total ≤ 2^(4*w.length+6) :=
  Nat.le_trans (all_words w) (budget_power _)

theorem menus_half (x : Source) : x.menuEntries ≤ (encode x).length / 2 := by
  rw [length]; omega

/-- Each proposal of a valid source includes a length delimiter and at
least one state index. The index itself occupies at least one bit. -/
theorem menus_quarter (x : Source) (ok : x.Valid) :
    x.menuEntries ≤ (encode x).length / 4 := by
  have le := x.menu_bound ok
  have extra := Nat.mul_le_mul_left x.memberships (indexWidth_pos x.states.val)
  rw [length, Nat.mul_add x.memberships, Nat.mul_one]
  omega

theorem profile_cap {w : Word} {x : Source} (hx : decode w = some x) (s : Fin x.states.val) :
    entries (x.rows s).menus ≤ 2^(w.length / 2) := by
  rw [(decode_iff ..).mp hx]
  exact widen (entries_bound _) (Nat.le_trans (x.local_choices s) (menus_half x))

theorem valid_cap {w : Word} {x : Source} (hx : decode w = some x) (ok : x.Valid) :
    x.target.game.transitionCount ≤ w.length * 2^(w.length / 4) := by
  rw [GameBounds.count_eq]
  change x.total (fun i => entries (x.rows i).menus) ≤ _
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (decoded hx).states)
  apply x.total_le
  intro s
  rw [(decode_iff ..).mp hx]
  exact widen (entries_bound _) (Nat.le_trans (x.local_choices s) (menus_quarter x ok))

theorem emitted_length {w v : Word} (h : (execute w).1 = .emitted v) :
    v.length ≤ w.length + rowLimit w.length := by
  rw [erasure] at h
  obtain ⟨x, rfl, _, _⟩ := (emitted_iff ..).mp h
  have cap := (fits x).output
  rw [h] at cap
  exact cap

end ATL.Encoding.Listed.Wire
