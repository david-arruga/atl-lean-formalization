import ATL.Completeness.NormalForm
import ATL.Deduction.Soundness

/-!
The local obligations for labelled children in Goranko and van Drimmelen,
Definition 32. Each legal joint profile indexes a child. Distinct profiles
can lead to the same game state. This specification is independent of the
construction of locally consistent trees from syntactically consistent labels.
-/
namespace ATL.NormalForm
variable {Agent Atom State : Type}

/-- Definitions 21–22. For an eventuality return the formula witnessing its
fulfilment now: the target of positive U, or the dual guard of negative G. -/
def fulfilment : NormalForm Agent Atom → Option (NormalForm Agent Atom)
  | .until false _ _ ψ => some ψ
  | .always true _ φ => some φ.dual
  | _ => none

/-- The two temporal invariant forms in Definition 22. -/
def IsInvariant : NormalForm Agent Atom → Prop
  | .always false .. | .until true .. => True
  | _ => False

theorem satisfies_dual (M : Model Agent State Atom) (s : State) (φ : NormalForm Agent Atom) :
    M.Satisfies φ.dual.toFormula s ↔ ¬ M.Satisfies φ.toFormula s := by
  let v (χ : Formula Agent Atom) := M.Satisfies χ s
  exact (M.propEval_satisfies _ s).symm.trans
    ((propEval_dual v φ).trans (not_congr (M.propEval_satisfies _ s)))

/-- The parent and child labels are arbitrary. A positive X requires a
uniform coalition move. A negative X permits a different completion of each move. -/
structure LocalConditions (G : Game Agent State) (s : State)
    (parent : NormalForm Agent Atom → Prop)
    (child : ((a : Agent) → G.Action s a) → NormalForm Agent Atom → Prop) : Prop where
  positive : ∀ A φ, parent (.next false A φ) →
    ∃ m : G.CoalitionMove A s, ∀ j, G.Compatible A s m j → child j φ
  negative : ∀ A φ, parent (.next true A φ) →
    ∀ m : G.CoalitionMove A s, ∃ j, G.Compatible A s m j ∧ child j φ.dual

/-- Labelling actual states with their true normal formulas satisfies both
local clauses, at every state of the game. -/
theorem localConditions_of_satisfaction (M : Model Agent State Atom) (s : State) :
    LocalConditions M.toGame s (fun φ => M.Satisfies φ.toFormula s)
      (fun j φ => M.Satisfies φ.toFormula (M.next s j)) := by
  constructor
  · intro A φ h
    exact (M.satisfies_next_iff_cpre A φ.toFormula s).mp h
  · intro A φ h m
    classical
    apply Classical.byContradiction
    intro noReply
    apply h ((M.satisfies_next_iff_cpre ..).mpr ⟨m, ?_⟩)
    intro j hj
    exact Classical.byContradiction fun hn =>
      noReply ⟨j, hj, (satisfies_dual ..).mpr hn⟩

end ATL.NormalForm
