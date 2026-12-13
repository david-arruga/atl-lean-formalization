import ATL.Semantics

/-! Regrouping players without changing the state histories.
Each new player controls a tuple of the old actions in its fibre. This
includes singleton dummy menus (empty fibres) and the product of all
outside menus in Goranko and Shkatov (2009), Theorem 2.24. -/

namespace ATL.Model
variable {A B S P : Type} (M : Model A S P) (r : A → B)

/-- A player b acts for every a mapped to b. A full profile is evaluated
by reading the component of each a at its unique owner. -/
def bundlePlayers : Model B S P where
  Action s b := (a : A) → r a = b → M.Action s a
  actionNonempty s _ := ⟨fun a _ => Classical.choice (M.actionNonempty s a)⟩
  next s j := M.next s (fun a => j (r a) a rfl)
  label := M.label

/-- An unused player has a singleton action type at every state. -/
theorem bundlePlayers_dummy (b : B) (unused : ∀ a, r a ≠ b) (s : S) :
    Subsingleton ((M.bundlePlayers r).Action s b) := by
  constructor
  intro x y
  funext a h
  exact (unused a h).elim

/-- Unpack one strategy into synchronized components on the same histories. -/
def unbundleStrategy (C : B → Prop) (F : (M.bundlePlayers r).Strategy C) :
    M.Strategy (fun a => C (r a)) :=
  fun xs s a ha => F xs s (r a) ha a rfl

/-- The two strategies have exactly the same state paths. The backward
direction packs the complete profile explaining each observed step. -/
theorem outcome_bundlePlayers_iff (C : B → Prop) (s : S)
    (F : (M.bundlePlayers r).Strategy C) (path : Nat → S) :
    (M.bundlePlayers r).Outcome C s F path ↔
      M.Outcome (fun a => C (r a)) s (M.unbundleStrategy r C F) path := by
  constructor
  · intro h
    refine ⟨h.1, fun n => ?_⟩
    obtain ⟨j, hj, step⟩ := h.2 n
    exact ⟨fun a => j (r a) a rfl, fun a ha =>
      congrArg (fun u => u a rfl) (hj (r a) ha), step⟩
  · intro h
    refine ⟨h.1, fun n => ?_⟩
    obtain ⟨j, hj, step⟩ := h.2 n
    refine ⟨fun _ a _ => j a, ?_, step⟩
    intro b hb
    funext a eq
    subst b
    exact hj a hb

/-- Regrouping preserves any state-path objective for a coalition of whole
fibres. It need not preserve powers of a proper part of a fibre. -/
theorem enforces_bundlePlayers_iff (C : B → Prop) (s : S) (W : (Nat → S) → Prop) :
    (M.bundlePlayers r).Enforces C s W ↔ M.Enforces (fun a => C (r a)) s W := by
  constructor
  · rintro ⟨F, win⟩
    exact ⟨M.unbundleStrategy r C F, fun path h =>
      win path ((M.outcome_bundlePlayers_iff r C s F path).mpr h)⟩
  · rintro ⟨F, win⟩
    let H : (M.bundlePlayers r).Strategy C :=
      fun xs t _ hb a eq => F xs t a (Eq.mpr (congrArg C eq) hb)
    exact ⟨H, fun path h => win path ((M.outcome_bundlePlayers_iff r C s H path).mp h)⟩

/-- The corresponding controllable predecessors agree on every target. -/
theorem cpre_bundlePlayers_iff (C : B → Prop) (T : S → Prop) (s : S) :
    (M.bundlePlayers r).cpre C T s ↔ M.cpre (fun a => C (r a)) T s := by
  rw [← Game.strategic_next_iff_cpre, ← Game.strategic_next_iff_cpre]
  exact M.enforces_bundlePlayers_iff r C s (fun path => T (path 1))

end ATL.Model
