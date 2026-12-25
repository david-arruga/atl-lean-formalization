import ATL.Model.FiniteClock

/-! Finitely bounded evaluation games on the classical ATL fragment.
GKR18 Definitions 3.1, 3.3 and 3.5–3.10, with G expanded as false R.
A strategy specifies both roles. Negation exchanges the two players.
The game itself uses no object-level satisfaction or predecessor oracle. -/
namespace ATL.FiniteClock
variable {Agent S Atom : Type} (M : Model Agent S Atom)

local notation "F" => Formula Agent Atom
local notation "C" => Agent → Prop

/-- Each field is indexed by the data of its position. The controller
announces a budget and a policy. Its opponent supplies a policy for
each possible announcement. In an embedded game the original state
is still available, as in GKR18 Remark 3.9. -/
structure Strategy where
  left : F → F → S → Bool
  proposal : (A : C) → F → (s : S) → M.CoalitionMove A s
  response : (A : C) → F → (s : S) → M.CompletionMove A s
  controlU : (A : C) → F → F → S → Nat × Offer M.toGame A
  opposeU : (A : C) → F → F → S → Nat → Reply M.toGame A
  controlG : (A : C) → F → S → Nat × Reply M.toGame A
  opposeG : (A : C) → F → S → Nat → Offer M.toGame A

/-- Outcome of the unique play for a pair of strategies, from the
current verifier's perspective. At an exit, resume at the same state
with the selected operand. An exit at false loses immediately. -/
def play : F → Strategy M → Strategy M → S → Prop
  | .atom a, _, _, s => M.label s a
  | .neg f, v, w, s => ¬ play f w v s
  | .disj f g, v, w, s => if v.left f g s then play f v w s else play g v w s
  | .next A f, v, w, s =>
    play f v w (step M.toGame A s (v.proposal A f s) (w.response A f s))
  | .until A f g, v, w, s =>
    let c := v.controlU A f g s
    playU c.2 (w.opposeU A f g s c.1) (play f v w) (play g v w) c.1 s
  | .always A f, v, w, s =>
    let c := w.controlG A f s
    playR (v.opposeG A f s c.1) c.2 (fun _ => False) (play f v w) c.1 s

def VerifierWins (f : F) (s : S) : Prop :=
  ∃ v, ∀ w, play M f v w s

def FalsifierWins (f : F) (s : S) : Prop :=
  ∃ w, ∀ v, ¬ play M f v w s

/-- Auxiliary regions for strategy synthesis. No branching assumption. -/
def region : F → S → Prop
  | .atom a => fun s => M.label s a
  | .neg f => fun s => ¬ region f s
  | .disj f g => fun s => region f s ∨ region g s
  | .next A f => M.cpre A (region f)
  | .until A f g => fun s => ∃ n, M.untilLayer A (region f) (region g) n s
  | .always A f => fun s => ∀ n, releaseLayer M.toGame A (fun _ => False) (region f) n s

noncomputable section
open Classical

private def clock (good : Nat → Prop) : Nat :=
  if h : ∃ n, good n then h.choose else 0

private theorem clock_spec {good : Nat → Prop} (h : ∃ n, good n) : good (clock good) := by
  rw [clock, dif_pos h]
  exact h.choose_spec

/-- One strategy per player suffices simultaneously at all positions
where that player can win. The moves ignore the initial clock and
state once the embedded game has started. -/
def policy : Strategy M where
  left f _ s := decide (region M f s)
  proposal A f := propose M.toGame A (region M f)
  response A f := respond M.toGame A (region M f)
  controlU A f g s :=
    ⟨clock (fun n => M.untilLayer A (region M f) (region M g) n s),
      offerU M.toGame A (region M f) (region M g)⟩
  opposeU A f g _ _ := replyU M.toGame A (region M f) (region M g)
  controlG A f s :=
    ⟨clock (fun n => ¬ releaseLayer M.toGame A (fun _ => False) (region M f) n s),
      replyR M.toGame A (fun _ => False) (region M f)⟩
  opposeG A f _ _ := offerR M.toGame A (fun _ => False) (region M f)

/-- Simultaneous induction supplies the two opposite roles needed under
negation. Each conclusion is against an arbitrary opposing strategy. -/
theorem policy_wins (f : F) (o : Strategy M) (s : S) :
    (region M f s → play M f (policy M) o s) ∧
    (¬ region M f s → ¬ play M f o (policy M) s) := by
  induction f generalizing s with
  | atom a => exact ⟨id, id⟩
  | neg f ih =>
    exact ⟨(ih s).2, fun h lose => lose ((ih s).1 (not_not.mp h))⟩
  | disj f g ih jh =>
    simp only [region, play]
    constructor
    · intro h
      by_cases yes : region M f s
      · rw [if_pos (show (policy M).left f g s = true from decide_eq_true yes)]
        exact (ih s).1 yes
      · rw [if_neg (show (policy M).left f g s ≠ true from
          fun e => yes (of_decide_eq_true e))]
        exact (jh s).1 (h.resolve_left yes)
    · intro h
      split
      · exact (ih s).2 (fun x => h (.inl x))
      · exact (jh s).2 (fun x => h (.inr x))
  | next A f ih =>
    simp only [region, play]
    exact ⟨fun h => (ih _).1 (step_yes M.toGame A h _),
      fun h => (ih _).2 (step_no M.toGame A h _)⟩
  | «until» A f g ih jh =>
    simp only [region, play]
    constructor
    · intro h
      exact until_yes (fun t => (ih t).1) (fun t => (jh t).1) _ (clock_spec h)
    · intro h
      exact until_no (fun t => (ih t).2) (fun t => (jh t).2) _ (not_exists.mp h _)
  | always A f ih =>
    simp only [region, play]
    constructor
    · intro h
      exact release_yes (fun _ => id) (fun t => (ih t).1) _ (h _)
    · intro h
      exact release_no (fun _ => id) (fun t => (ih t).2) _ (clock_spec (not_forall.mp h))

end

theorem verifier_iff_region (f : F) (s : S) :
    VerifierWins M f s ↔ region M f s := by
  constructor
  · rintro ⟨v, win⟩
    exact Classical.byContradiction fun h => (policy_wins M f v s).2 h (win _)
  · exact fun h => ⟨policy M, fun w => (policy_wins M f w s).1 h⟩

theorem falsifier_iff_not_region (f : F) (s : S) :
    FalsifierWins M f s ↔ ¬ region M f s := by
  constructor
  · rintro ⟨w, win⟩ h
    exact win _ ((policy_wins M f w s).1 h)
  · exact fun h => ⟨policy M, fun v => (policy_wins M f v s).2 h⟩

/-- All budgets matter for G, including zero. -/
theorem verifier_always (A : C) (f : F) (s : S) :
    VerifierWins M (.always A f) s ↔
      ∀ n, releaseLayer M.toGame A (fun _ => False) (VerifierWins M f) n s := by
  have eq := funext fun t => propext (verifier_iff_region M f t)
  rw [verifier_iff_region, eq, region]

/-- The uniform finite deadline precedes all replies in U. -/
theorem verifier_until (A : C) (f g : F) (s : S) :
    VerifierWins M (.until A f g) s ↔
      ∃ n, M.untilLayer A (VerifierWins M f) (VerifierWins M g) n s := by
  have eq (x : F) := funext fun t => propext (verifier_iff_region M x t)
  rw [verifier_iff_region, eq f, eq g, region]

/-- The only uses of image-finiteness are passing to the union of
until layers and to the intersection of safety approximants. -/
theorem region_eq_satisfies (finite : M.ImageFinite) (f : F) :
    region M f = M.Satisfies f := by
  induction f with
  | atom a => rfl
  | neg f ih => funext s; simp only [region, Model.Satisfies, ih]
  | disj f g ih jh => funext s; simp only [region, Model.Satisfies, ih, jh]
  | next A f ih =>
    rw [region, ih]
    exact funext fun s => propext (M.strategic_next_iff_cpre A s (M.Satisfies f)).symm
  | «until» A f g ih jh =>
    rw [region, ih, jh]
    exact funext fun s => propext (M.reachUntil_iff_exists_layer finite A
      (M.Satisfies f) (M.Satisfies g) s).symm
  | always A f ih =>
    rw [region, ih]
    exact funext fun s => propext (safe_iff_all_clocks M.toGame A finite (M.Satisfies f) s).symm

/-- GKR18 Theorems 4.29 and 5.1, common classical fragment. -/
theorem verifier_iff_positional (finite : M.ImageFinite) (f : F) (s : S) :
    VerifierWins M f s ↔ M.SatisfiesPositional f s := by
  rw [verifier_iff_region, region_eq_satisfies M finite,
    M.satisfiesPositional_eq_of_imageFinite finite]

theorem falsifier_iff_not_positional (finite : M.ImageFinite) (f : F) (s : S) :
    FalsifierWins M f s ↔ ¬ M.SatisfiesPositional f s := by
  rw [falsifier_iff_not_region, region_eq_satisfies M finite,
    M.satisfiesPositional_eq_of_imageFinite finite]


/-- The exit at false in the G rule agrees with the derived falsity
formula at the level of winning positions, including off the finite-image class. -/
theorem verifier_false (a : Atom) (s : S) :
    ¬ VerifierWins M (.falsity a) s := by
  classical
  simp [verifier_iff_region, Formula.falsity, Formula.truth, region]

theorem verifier_eventually (a : Atom) (A : C) (f : F) (s : S) :
    VerifierWins M (.eventually a A f) s ↔
      ∃ n, M.untilLayer A (fun _ => True) (VerifierWins M f) n s := by
  have eq : VerifierWins M (.truth a) = (fun _ => True) := by
    classical
    funext t
    simp [verifier_iff_region, Formula.truth, region]
    exact Classical.em _
  rw [Formula.eventually, verifier_until, eq]

end ATL.FiniteClock
