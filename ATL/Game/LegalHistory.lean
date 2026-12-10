import ATL.Semantics

/-! Legal-history strategies as an equivalent presentation of AHK §3.2. -/
namespace ATL.Game

variable {Agent State : Type} (G : Game Agent State)

/-- Earlier states in chronological order, followed by the current state. -/
inductive LegalHistory : List State → State → Prop where
  | start (s) : LegalHistory [] s
  | step {xs s} : LegalHistory xs s → (j : (a : Agent) → G.Action s a) →
      LegalHistory (xs ++ [s]) (G.next s j)

abbrev LegalStrategy (C : Agent → Prop) :=
  (xs : List State) → (s : State) → G.LegalHistory xs s → G.CoalitionMove C s

def restrictStrategy {C} (F : G.Strategy C) : G.LegalStrategy C := fun xs s _ => F xs s

noncomputable def extendStrategy {C} (F : G.LegalStrategy C) : G.Strategy C := by
  classical
  exact fun xs s => if h : G.LegalHistory xs s then F xs s h
    else fun a _ => Classical.choice (G.actionNonempty s a)

@[simp] theorem restrict_extend {C} (F : G.LegalStrategy C) :
    G.restrictStrategy (G.extendStrategy F) = F := by
  funext xs s h
  simp [restrictStrategy, extendStrategy, h]

/-- Every move on the play must respect the strategy on its legal prefix. -/
def LegalOutcome (C : Agent → Prop) (s : State) (F : G.LegalStrategy C) (path : Nat → State) :=
  path 0 = s ∧ ∀ i, ∃ h : G.LegalHistory (past path i) (path i),
    G.moveOutcome C (path i) (F _ _ h) (path (i+1))

theorem legalOutcome_restrict_iff {C s} (F : G.Strategy C) (path : Nat → State) :
    G.LegalOutcome C s (G.restrictStrategy F) path ↔ G.Outcome C s F path := by
  constructor
  · rintro ⟨start, steps⟩
    exact ⟨start, fun i => (steps i).choose_spec⟩
  · intro out
    have legal (i : Nat) : G.LegalHistory (past path i) (path i) := by
      induction i with
      | zero => exact .start _
      | succ i ih =>
        obtain ⟨j, _, step⟩ := out.2 i
        exact step ▸ ih.step j
    exact ⟨out.1, fun i => ⟨legal i, out.2 i⟩⟩

end ATL.Game

namespace ATL.Model

/-- Restricting the domain of strategies to legal histories preserves every path objective. -/
theorem enforces_iff_legalStrategy {Agent State Atom : Type} (M : Model Agent State Atom)
    (C : Agent → Prop) (s : State) (P : (Nat → State) → Prop) :
    M.Enforces C s P ↔ ∃ F : M.LegalStrategy C, ∀ path, M.LegalOutcome C s F path → P path := by
  constructor
  · rintro ⟨F, wins⟩
    exact ⟨M.restrictStrategy F, fun path out => wins path ((M.legalOutcome_restrict_iff F path).mp out)⟩
  · rintro ⟨F, wins⟩
    refine ⟨M.extendStrategy F, fun path out => wins path ?_⟩
    simpa using (M.legalOutcome_restrict_iff (M.extendStrategy F) path).mpr out

end ATL.Model
