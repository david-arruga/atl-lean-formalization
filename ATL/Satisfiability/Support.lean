import ATL.Model.BundlePlayers
import ATL.Completeness.FiniteModel

/-! Player support in original ATL. Names that do not occur in a coalition
annotation need no distinct image. The ambient player set, on the other
hand, determines which actions are available to outsiders. -/

namespace ATL
variable {A B D P S : Type}

namespace Formula

/-- Players mentioned in at least one coalition annotation. -/
def support : Formula A P → A → Prop
  | .atom _, _ => False
  | .neg f, a => f.support a
  | .disj f g, a => f.support a ∨ g.support a
  | .next C f, a | .always C f, a => C a ∨ f.support a
  | .until C f g, a => C a ∨ f.support a ∨ g.support a

/-- Direct image of a coalition under a player assignment. -/
def imagePlayers (i : A → B) (C : A → Prop) (b : B) : Prop :=
  ∃ a, C a ∧ i a = b

/-- Rename coalition members throughout the formula, keeping the atoms. -/
def renamePlayers (i : A → B) : Formula A P → Formula B P
  | .atom a => .atom a
  | .neg f => .neg (f.renamePlayers i)
  | .disj f g => .disj (f.renamePlayers i) (g.renamePlayers i)
  | .next C f => .next (imagePlayers i C) (f.renamePlayers i)
  | .always C f => .always (imagePlayers i C) (f.renamePlayers i)
  | .until C f g => .until (imagePlayers i C) (f.renamePlayers i) (g.renamePlayers i)

@[simp] theorem renamePlayers_id (f : Formula A P) : f.renamePlayers id = f := by
  have image (C : A → Prop) : imagePlayers id C = C := by
    funext a
    simp [imagePlayers]
  induction f <;> simp_all [renamePlayers]

/-- Renaming introduces exactly the images of the original names. -/
theorem support_renamePlayers (f : Formula A P) (i : A → B) (b : B) :
    (f.renamePlayers i).support b ↔ imagePlayers i f.support b := by
  have union (C D : A → Prop) :
      imagePlayers i (fun a => C a ∨ D a) b ↔ imagePlayers i C b ∨ imagePlayers i D b := by
    constructor
    · rintro ⟨a, h | h, e⟩
      · exact .inl ⟨a, h, e⟩
      · exact .inr ⟨a, h, e⟩
    · rintro (⟨a, h, e⟩ | ⟨a, h, e⟩)
      · exact ⟨a, .inl h, e⟩
      · exact ⟨a, .inr h, e⟩
  induction f with
  | atom => simp [support, renamePlayers, imagePlayers]
  | neg _ ih => exact ih
  | disj _ _ ih jh => exact (or_congr ih jh).trans (union _ _).symm
  | next _ _ ih | always _ _ ih => exact (or_congr Iff.rfl ih).trans (union _ _).symm
  | «until» _ _ _ ih jh =>
    exact (or_congr Iff.rfl ((or_congr ih jh).trans (union _ _).symm)).trans (union _ _).symm

/-- Distinct names mentioned by the formula must stay distinct. -/
def Faithful (f : Formula A P) (i : A → B) : Prop :=
  ∀ a b, f.support a → f.support b → i a = i b → a = b

/-- Some player of the new signature is outside the renamed support. -/
def HasOutsider (f : Formula A P) (i : A → B) : Prop :=
  ∃ b, ∀ a, f.support a → i a ≠ b

/-- Each named player's new fibre consists exactly of its old representative. -/
def Respects (f : Formula A P) (i : A → B) (j : A → D) (r : B → D) : Prop :=
  ∀ a, f.support a → ∀ b, j a = r b ↔ i a = b

private theorem image_eq {i : A → B} {j : A → D} {r : B → D} {C : A → Prop}
    (h : ∀ a, C a → ∀ b, j a = r b ↔ i a = b) :
    (fun b => imagePlayers j C (r b)) = imagePlayers i C := by
  funext b
  apply propext
  exact ⟨fun ⟨a, ha, e⟩ => ⟨a, ha, (h a ha b).mp e⟩,
         fun ⟨a, ha, e⟩ => ⟨a, ha, (h a ha b).mpr e⟩⟩

/-- Pointwise truth is preserved for every subformula. The same relation on
players works for all nested strategic operators, including under negation. -/
theorem satisfies_renamePlayers (f : Formula A P) (M : Model B S P)
    (i : A → B) (j : A → D) (r : B → D) (h : f.Respects i j r) :
    (M.bundlePlayers r).Satisfies (f.renamePlayers j) = M.Satisfies (f.renamePlayers i) := by
  induction f with
  | atom => rfl
  | neg f ih =>
    funext s
    simp only [renamePlayers, Model.Satisfies, ih h]
  | disj f g ih jh =>
    funext s
    simp only [renamePlayers, Model.Satisfies, ih (fun a ha => h a (.inl ha)),
      jh (fun a ha => h a (.inr ha))]
  | next C f ih | always C f ih =>
    have e := image_eq (C := C) (i := i) (j := j) (r := r) (fun a ha => h a (.inl ha))
    funext s
    simp only [renamePlayers, Model.Satisfies, Model.enforces_bundlePlayers_iff, e,
      ih (fun a ha => h a (.inr ha))]
  | «until» C f g ih jh =>
    have e := image_eq (C := C) (i := i) (j := j) (r := r) (fun a ha => h a (.inl ha))
    funext s
    simp only [renamePlayers, Model.Satisfies, Model.enforces_bundlePlayers_iff, e,
      ih (fun a ha => h a (.inr (.inl ha))), jh (fun a ha => h a (.inr (.inr ha)))]

/-- Adding players by an injection preserves the whole truth region in the
expanded model. Players outside the image have singleton menus. -/
theorem satisfies_dummy_extension (f : Formula A P) (M : Model A S P)
    (j : A → B) (inj : ∀ a b, j a = j b → a = b) :
    (M.bundlePlayers j).Satisfies (f.renamePlayers j) = M.Satisfies f := by
  have respect : f.Respects id j j :=
    fun a _ b => ⟨inj a b, fun h => congrArg j h⟩
  simpa only [renamePlayers_id] using f.satisfies_renamePlayers M id j j respect

/-- Send named players to their new representatives. All remaining players
can be sent to a single outsider if the target has one. If the source is
tight, the second case is impossible. -/
theorem exists_regrouping {f : Formula A P} {i : A → B} {j : A → D}
    (hi : f.Faithful i) (hj : f.Faithful j)
    (room : f.HasOutsider i → f.HasOutsider j) :
    ∃ r : B → D, f.Respects i j r := by
  classical
  have chooseOwner (b : B) : ∃ d : D, ∀ a, f.support a → (j a = d ↔ i a = b) := by
    by_cases named : ∃ a, f.support a ∧ i a = b
    · obtain ⟨x, hx, rfl⟩ := named
      exact ⟨j x, fun a ha =>
        ⟨fun e => congrArg i (hj a x ha hx e), fun e => congrArg j (hi a x ha hx e)⟩⟩
    · have unused : ∀ a, f.support a → i a ≠ b :=
        fun a ha e => named ⟨a, ha, e⟩
      obtain ⟨d, hd⟩ := room ⟨b, unused⟩
      exact ⟨d, fun a ha =>
        ⟨fun e => (hd a ha e).elim, fun e => (unused a ha e).elim⟩⟩
  exact ⟨fun b => (chooseOwner b).choose, fun a ha b => (chooseOwner b).choose_spec a ha⟩

variable {k l p : Nat}

/-- A finite witness transfers if the target can accommodate the outside
actions. The product model gives pointwise truth. The finite model theorem
then returns a table on the required signature without a size guarantee. -/
theorem rename_finiteSatisfiable {f : Formula A (Fin p)} {i : A → Fin k} {j : A → Fin l}
    (players : 0 < l) (hi : f.Faithful i) (hj : f.Faithful j)
    (room : f.HasOutsider i → f.HasOutsider j)
    (sat : FiniteSatisfiable (f.renamePlayers i)) :
    FiniteSatisfiable (f.renamePlayers j) := by
  obtain ⟨r, hr⟩ := exists_regrouping hi hj room
  obtain ⟨_, G, s, h⟩ := sat
  apply finiteSatisfiable_of_satisfies players f.baseAtom (G.toModel.bundlePlayers r) (s := s)
  rwa [f.satisfies_renamePlayers G.toModel i j r hr]

/-- Tight satisfiability uses exactly the named players. The carrier is
positive, so formulas of empty support have no tight instance here. -/
def TightSatisfiable (f : Formula A (Fin p)) : Prop :=
  ∃ k, ∃ i : A → Fin k, f.Faithful i ∧ ¬ f.HasOutsider i ∧ FiniteSatisfiable (f.renamePlayers i)

/-- The finite carrier may include unnamed players. -/
def GenerallySatisfiable (f : Formula A (Fin p)) : Prop :=
  ∃ k, ∃ i : A → Fin k, f.Faithful i ∧ FiniteSatisfiable (f.renamePlayers i)

/-- Any positive exact enumeration decides the tight problem. -/
theorem tight_iff {f : Formula A (Fin p)} {i : A → Fin k}
    (players : 0 < k) (hi : f.Faithful i) (exactNames : ¬ f.HasOutsider i) :
    f.TightSatisfiable ↔ FiniteSatisfiable (f.renamePlayers i) := by
  refine ⟨?_, fun sat => ⟨k, i, hi, exactNames, sat⟩⟩
  rintro ⟨_, _, hj, tight, sat⟩
  exact rename_finiteSatisfiable players hj hi (fun h => (tight h).elim) sat

/-- A single strict extension suffices even for witnesses on a tight carrier.
This combines dummy extension with the two cases of GS09, Corollary 2.25. -/
theorem general_iff_strict {f : Formula A (Fin p)} {i : A → Fin k}
    (hi : f.Faithful i) (extra : f.HasOutsider i) :
    f.GenerallySatisfiable ↔ FiniteSatisfiable (f.renamePlayers i) := by
  refine ⟨?_, fun sat => ⟨k, i, hi, sat⟩⟩
  rintro ⟨_, _, hj, sat⟩
  have pos : 0 < k := Nat.zero_lt_of_lt extra.choose.isLt
  exact rename_finiteSatisfiable pos hj hi (fun _ => extra) sat

/-- GS09, Theorem 2.24, for any two strict finite extensions. -/
theorem strict_extensions_iff {f : Formula A (Fin p)} {i : A → Fin k} {j : A → Fin l}
    (hi : f.Faithful i) (hj : f.Faithful j) (ei : f.HasOutsider i) (ej : f.HasOutsider j) :
    FiniteSatisfiable (f.renamePlayers i) ↔ FiniteSatisfiable (f.renamePlayers j) :=
  (general_iff_strict hi ei).symm.trans (general_iff_strict hj ej)

/-- If the original carrier enumerates the support, the shifted names
leave precisely player zero fresh. This also applies to an empty carrier. -/
theorem general_iff_one_more (f : Formula (Fin k) (Fin p)) :
    f.GenerallySatisfiable ↔ FiniteSatisfiable (f.renamePlayers Fin.succ) := by
  apply general_iff_strict
  · exact fun _ _ _ _ e => Fin.succ_inj.mp e
  · exact ⟨0, fun a _ => Fin.succ_ne_zero a⟩

/-- With empty support, general satisfiability needs only one player and
there is no positive tight carrier. Empty coalitions are still permitted. -/
theorem empty_support (f : Formula A (Fin p)) (empty : ∀ a, ¬ f.support a) :
    ¬ f.TightSatisfiable ∧
      (f.GenerallySatisfiable ↔ FiniteSatisfiable (f.renamePlayers (fun _ => (0 : Fin 1)))) := by
  constructor
  · rintro ⟨_, _, _, tight, _, G, _⟩
    exact tight ⟨⟨0, G.players_pos⟩, fun a ha => (empty a ha).elim⟩
  · exact general_iff_strict (fun a _ ha => (empty a ha).elim)
      ⟨0, fun a ha => (empty a ha).elim⟩

end Formula
end ATL
