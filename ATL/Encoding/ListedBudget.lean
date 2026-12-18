import ATL.Encoding.ListedCompiler
import ATL.Encoding.ProfileCost

/-! Aggregate the three observable quantities independently. Profile
construction counts generated suffix profiles as well as complete ones.
These counts start at typed menus and do not price a machine instruction. -/
namespace ATL.Encoding.Listed
variable {k p q : Nat}

namespace Row
variable (r : Row k p q)

def build := ProfileCost.build (fun a => (r.menus a).val)
  (fun a => List.finRange (r.menus a).val)

theorem build_profiles : r.build.1 = fullProfiles r.menus :=
  ProfileCost.erase _ _

theorem build_bound : r.build.2 ≤ (k+1) * entries r.menus := by
  rw [← GameBounds.product_eq]
  exact (ProfileCost.bound _ _ (fun a => (r.menus a).property)
    (fun a => Nat.le_of_eq List.length_finRange)).2

end Row

private theorem sum_bound {α : Type} (xs : List α) (f : α → Nat) (N : Nat)
    (h : ∀ a, f a ≤ N) : (xs.map f).sum ≤ xs.length * N := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih (h a)

namespace Source
variable (x : Source)

def total (f : Fin x.states.val → Nat) := ((List.finRange x.states.val).map f).sum
def memberships := x.total fun s => (x.rows s).weight
def menuEntries := x.total fun s => choices (x.rows s).menus
def profileCells := x.total fun s => (x.rows s).build.2
def inspections := (x.reports.map Row.Report.inspections).sum
def framing := x.players.val + 1 + (x.atoms.val + 1) + (x.states.val + 1) +
  indexWidth x.states.val + x.formula.payloadBits (indexWidth x.atoms.val)

theorem local_weight (s : Fin x.states.val) : (x.rows s).weight ≤ x.memberships :=
  GameBounds.one_le_sum _ (fun i => (x.rows i).weight) (List.mem_finRange s)

theorem local_choices (s : Fin x.states.val) : choices (x.rows s).menus ≤ x.menuEntries :=
  GameBounds.one_le_sum _ (fun i => choices (x.rows i).menus) (List.mem_finRange s)

theorem menu_bound (ok : x.Valid) : x.menuEntries ≤ x.memberships :=
  GameBounds.sum_mono _ _ _ (fun s => (x.rows s).choices_le (ok s))

theorem total_le (f : Fin x.states.val → Nat) (N : Nat)
    (h : ∀ a, f a ≤ N) : x.total f ≤ x.states.val * N := by
  simpa only [total, List.length_finRange] using sum_bound (List.finRange x.states.val) f N h

theorem profile_bound :
    x.profileCells ≤ x.states.val * ((x.players.val+1) * 2^x.menuEntries) := by
  apply x.total_le
  intro s
  exact Nat.le_trans (x.rows s).build_bound (Nat.mul_le_mul_left _
    (Nat.le_trans (entries_bound _) (Nat.pow_le_pow_right (by decide) (x.local_choices s))))

def scanBudget (m : Nat) :=
  x.states.val * (2^m * (m + x.players.val + 1 +
    (x.states.val * (x.memberships + 2*x.players.val + 2) + 1)))

/-- This includes the work of testing malformed intersections. -/
theorem inspection_bound : x.inspections ≤ x.scanBudget x.menuEntries := by
  unfold inspections reports
  rw [List.map_map]
  apply x.total_le
  intro s
  apply Nat.le_trans (x.rows s).run_bound
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (x.local_choices s))
  unfold Row.perProfile
  have a := x.local_choices s
  have b := Nat.mul_le_mul_left x.states.val (Nat.add_le_add_right
    (Nat.add_le_add_right (x.local_weight s) (2*x.players.val)) 2)
  omega

theorem valid_inspections (ok : x.Valid) : x.inspections ≤ x.scanBudget x.memberships := by
  apply Nat.le_trans x.inspection_bound
  have le := x.menu_bound ok
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) le) (by omega))

theorem valid_profiles (ok : x.Valid) :
    x.profileCells ≤ x.states.val * ((x.players.val+1) * 2^x.memberships) :=
  Nat.le_trans x.profile_bound (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (x.menu_bound ok))))

theorem output_length (ok : x.Valid) :
    (encodeGame x.target).length = x.framing + x.total (fun s =>
      x.atoms.val + (choices (x.rows s).menus + x.players.val) +
        entries (x.rows s).menus * indexWidth x.states.val) := by
  have size (s) : (x.target.rows s).size = x.atoms.val +
      (choices (x.rows s).menus + x.players.val) +
      entries (x.rows s).menus * indexWidth x.states.val := by
    rw [← GameRow.bits_length]
    exact ((x.rows s).run_bits (ok s) s ▸ (x.rows s).bits_length (ok s) s)
  rw [encodeGame_length]
  have eq := List.map_congr_left (l := List.finRange x.states.val) (fun s _ => size s)
  unfold target at eq ⊢
  dsimp only at eq ⊢
  rw [eq]
  unfold framing total
  rw [Nat.add_right_comm]

theorem output_bound {w : Word} (emitted : x.compile = some w) :
    w.length ≤ x.framing + x.states.val * (x.atoms.val +
      (x.memberships + x.players.val) + 2^x.memberships * indexWidth x.states.val) := by
  have ok : x.Valid := Classical.byContradiction fun no => by
    rw [x.rejected.mpr no] at emitted
    contradiction
  rw [x.compiled ok, Option.some.injEq] at emitted
  subst w
  rw [x.output_length ok]
  apply Nat.add_le_add_left
  apply x.total_le
  intro s
  have le := x.local_weight s
  have menus := Nat.le_trans ((x.rows s).choices_le (ok s)) le
  have rows := Nat.mul_le_mul_right (indexWidth x.states.val)
    (Nat.le_trans ((x.rows s).profiles_le (ok s)) (Nat.pow_le_pow_right (by decide) le))
  omega

/-- Compare the two size conventions from LMO08 §2. On duplicate-free
lists the source counts set memberships exactly. On repeated listings it
counts occurrences and can overestimate the extensional size. -/
theorem explicit_size (ok : x.Valid) :
    x.states.val + x.target.game.transitionCount ≤
      x.states.val + x.states.val * 2^x.memberships := by
  apply Nat.add_le_add_left
  rw [GameBounds.count_eq]
  change x.total (fun i => entries (x.rows i).menus) ≤ _
  apply x.total_le
  intro s
  exact Nat.le_trans ((x.rows s).profiles_le (ok s))
    (Nat.pow_le_pow_right (by decide) (x.local_weight s))

theorem players_le (ok : x.Valid) : x.players.val ≤ x.memberships := by
  let r := x.rows x.start
  have one (as : List (Fin x.players.val)) :
      as.length ≤ (as.map fun a => (r.menus a).val).sum := by
    induction as with
    | nil => exact Nat.le_refl _
    | cons a as ih =>
      rw [List.length_cons, List.map_cons, List.sum_cons]
      have h := (r.menus a).property
      omega
  have h := one (List.finRange x.players.val)
  rw [List.length_finRange] at h
  exact Nat.le_trans h (Nat.le_trans (r.choices_le (ok _)) (x.local_weight _))

/-- Joint bound for the three measured quantities. The label alphabet
and formula contribute separately from the membership count. -/
theorem events (w : Word) (emitted : x.compile = some w) :
    x.profileCells + x.inspections + w.length ≤
      x.states.val * ((x.players.val+1) * 2^x.memberships) +
      x.scanBudget x.memberships + (x.framing + x.states.val * (x.atoms.val +
      (x.memberships + x.players.val) + 2^x.memberships * indexWidth x.states.val)) := by
  have ok : x.Valid := Classical.byContradiction fun no => by
    rw [x.rejected.mpr no] at emitted
    contradiction
  exact Nat.add_le_add (Nat.add_le_add (x.valid_profiles ok) (x.valid_inspections ok))
    (x.output_bound emitted)

end Source
end ATL.Encoding.Listed
