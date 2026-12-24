import ATL.Encoding.ListedProjectComparison
import ATL.Encoding.ListedProjectExpandComparison

/-! Cost tests for the two literal translators.

These criteria concern the existing clocks. They do not choose a size
convention for a source or bound all implementations of a translation.
The forward test counts the actual prefixes including the selected rows.
The reverse test allows arbitrary valid listings, including repetitions. -/

namespace ATL.Encoding.Listed.Wire.Pull.Project
open Forward

namespace Expand.Full
variable {k p q u : Nat}

/-- Bits of the dictionary up to and including the referenced row,
plus one key-width counter field per row of this prefix. -/
def prefixSize (d : Fin q → Row k p u) (i : Fin q) : Nat :=
  let rs := prefixRows d i
  (dir rs).length + rs.length * indexWidth q

private theorem walk_floor (rs : List (Row k p u)) (w : Nat) :
    rs.length * w ≤ walk w rs := by
  induction rs with
  | nil => simp [walk]
  | cons r rs ih =>
    rw [show walk w (r::rs) = period w r + walk w rs from rfl,
      List.length_cons, Nat.succ_mul, period]
    omega

private theorem lookup_bounds (d : Fin q → Row k p u) (i : Fin q) :
    prefixSize d i ≤ fee d i ∧ fee d i ≤ 24 * prefixSize d i := by
  let rs := prefixRows d i
  have n : 0 < rs.length := by simp [rs, prefixRows]
  have w := indexWidth_pos q
  have a := Nat.le_mul_of_pos_left (indexWidth q) n
  have b := Nat.le_mul_of_pos_right rs.length w
  have c := walk_floor rs (indexWidth q)
  have f := walk_le rs (indexWidth q)
  rw [Nat.mul_add, Nat.mul_left_comm rs.length 2] at f
  change (dir rs).length + rs.length * indexWidth q ≤ _ ∧
    _ ≤ 24 * ((dir rs).length + rs.length * indexWidth q)
  unfold fee searchTime
  dsimp only
  unfold rs at *
  omega

private theorem all_lookups (d : Fin q → Row k p u) (is : List (Fin q)) :
    let v := (is.map (prefixSize d)).sum
    v ≤ fees d is ∧ fees d is ≤ 24 * v := by
  induction is with
  | nil => simp [fees]
  | cons i is ih =>
    have := lookup_bounds d i
    dsimp only at ih ⊢
    rw [List.map_cons, List.sum_cons, show fees d (i::is) = fee d i + fees d is from rfl]
    omega

/-- Count a prefix once per reference, including repetitions in the key list. -/
def prefixTotal (g : Bare.Game) : Nat :=
  let d := Bare.table g
  ((keysOf d).map (prefixSize d.dict)).sum

theorem prefix_bounds (g : Bare.Game) :
    2 * prefixTotal g ≤ duration g ∧
    duration g ≤ 936 * Measure.units (Bare.attach g)^3 + 48 * prefixTotal g := by
  let d := Bare.table g
  let B := Measure.units (Bare.attach g)
  have h : d.states.val = g.states.val + (Bare.attach g).game.transitionCount :=
    Forward.states (Bare.attach g)
  have base : g.players.val + g.atoms.val + g.states.val +
      (Bare.attach g).game.transitionCount ≤ B := Nat.le_refl _
  have s := setup_le d B (by omega) (by change g.states.val ≤ B; omega)
  have sig : d.players.val + d.atoms.val ≤ B := by
    change g.players.val + g.atoms.val ≤ B
    omega
  have pos := Nat.lt_of_lt_of_le d.states.property (show d.states.val ≤ B by omega)
  have sq : B ≤ B^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ pos
  have cube : B^2 ≤ B^3 := by rw [Nat.pow_succ _ 2]; exact Nat.le_mul_of_pos_right _ pos
  have f := all_lookups d.dict (keysOf d)
  have t : Gate.time (Bare.attach g) ≤ 831 * B^3 := Gate.cubic _
  change prefixTotal g ≤ fees d.dict (keysOf d) ∧ fees d.dict (keysOf d) ≤ 24 * prefixTotal g at f
  change 2 * prefixTotal g ≤ Gate.time (Bare.attach g) + 1 + 2 * time d ∧
    Gate.time (Bare.attach g) + 1 + 2 * time d ≤ 936 * B^3 + 48 * prefixTotal g
  unfold time
  omega

/-- Uniform cubic cost on a family under linear control of the signature
and structural counts. The size Z may be any independently justified measure. -/
theorem cubic_iff (family : Bare.Game → Prop) (Z : Bare.Game → Nat) (a : Nat)
    (base : ∀ g, family g → Measure.units (Bare.attach g) ≤ a * Z g) :
    (∃ c : Nat, ∀ g, family g → duration g ≤ c * Z g ^ 3) ↔
    (∃ c : Nat, ∀ g, family g → prefixTotal g ≤ c * Z g ^ 3) := by
  constructor
  · rintro ⟨c, h⟩
    refine ⟨c, fun g hg => ?_⟩
    have := (prefix_bounds g).1
    specialize h g hg
    omega
  · rintro ⟨c, h⟩
    refine ⟨936 * a^3 + 48 * c, fun g hg => ?_⟩
    apply Nat.le_trans (prefix_bounds g).2
    rw [Nat.add_mul, Nat.mul_assoc 936, Nat.mul_assoc 48, ← Nat.mul_pow]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (base g hg) _))
      (Nat.mul_le_mul_left _ (h g hg))

end Expand.Full

namespace Model

/-- Each profile is separately charged by Resolve. In particular duplicate
choices still appear in the product of the listed menu lengths. -/
theorem entries_floor (x : Source) (i : Fin x.states.val) :
    entries (x.rows i).menus ≤ Reader.time x := by
  let r := x.rows i
  have work (js : List r.Profile) : js.length ≤ Resolve.duration r js := by
    induction js with
    | nil => exact Nat.zero_le _
    | cons j js ih =>
      rw [List.length_cons, show Resolve.duration r (j :: js) =
        Resolve.charge (Resolve.fields r j) + Resolve.duration r js from rfl, Resolve.charge]
      omega
  have d := work (fullProfiles r.menus)
  rw [fullProfiles_length] at d
  have t : entries r.menus ≤ rowTime r := by
    unfold rowTime Resolve.time
    omega
  have h : rowTime r ≤ elapsed x (List.finRange x.states.val) :=
    GameBounds.one_le_sum _ (fun j => rowTime (x.rows j)) (List.mem_finRange i)
  apply Nat.le_trans t
  unfold Reader.time time
  omega

/-- Separate the cost of reading a long frame from the per-row product.
No reduction, validation or extra pass is inserted. -/
theorem frame_bound (x : Source) (a b : Nat)
    (len : (source x).length ≤ 2^a)
    (rows : ∀ i, entries (x.rows i).menus ≤ 2^b) :
    Reader.time x ≤ 2^(9 + b + 3*a) := by
  have h : x.players.val + 1 ≤ 2^a ∧ x.atoms.val ≤ 2^a ∧ x.states.val ≤ 2^a := by
    rw [bits] at len
    unfold Sets.modelBits Sets.labels at len
    omega
  apply Nat.le_trans (subtotal x _ _ h.1 h.2.1 h.2.2 len rows)
  unfold budget
  apply Nat.le_trans (Nat.mul_le_mul_right _ (show 384 ≤ 2^9 by decide))
  simp only [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- On valid sources these are first-halt times by Reader.first. The test
for a single exponential with linear exponent applies to any positive size.
The two caps have a common uniform constant, outside the input quantifier. -/
theorem exponential_iff (family : Source → Prop) (Z : Source → Nat)
    (pos : ∀ x, family x → 0 < Z x) :
    (∃ c : Nat, ∀ x, family x → Reader.time x ≤ 2^(c * Z x)) ↔
    (∃ c : Nat, ∀ x, family x → (source x).length ≤ 2^(c * Z x) ∧
      ∀ i, entries (x.rows i).menus ≤ 2^(c * Z x)) := by
  constructor
  · rintro ⟨c, h⟩
    refine ⟨c, fun x hx => ⟨?_, fun i => Nat.le_trans (entries_floor x i) (h x hx)⟩⟩
    specialize h x hx
    unfold Reader.time at h
    omega
  · rintro ⟨c, h⟩
    refine ⟨9 + 4*c, fun x hx => ?_⟩
    apply Nat.le_trans (frame_bound x _ _ (h x hx).1 (h x hx).2)
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.add_mul, Nat.mul_assoc 4]
    have := pos x hx
    omega

end Model
end ATL.Encoding.Listed.Wire.Pull.Project
