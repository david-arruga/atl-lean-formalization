import ATL.Semantics

/-! Composition of pure, history-dependent coalition strategies. Joint
compatibility at a step must be witnessed by a single full action profile. -/
namespace ATL.Game
variable {Agent State : Type} (G : Game Agent State) {A B : Agent → Prop}

/-- Use F on A and H on the other members of the union. -/
noncomputable def unionStrategy (F : G.Strategy A) (H : G.Strategy B) :
    G.Strategy (fun a => A a ∨ B a) := by
  classical
  exact fun xs s a hab => if ha : A a then F xs s a ha else H xs s a (hab.resolve_left ha)

/-- For strategies agreeing on shared members, a profile respects the union
exactly when it respects both instructions at the same history. -/
theorem compatible_union_iff (F : G.Strategy A) (H : G.Strategy B) (xs : List State) (s : State)
    (agree : ∀ a ha hb, F xs s a ha = H xs s a hb) (j : (a : Agent) → G.Action s a) :
    G.Compatible _ s (G.unionStrategy F H xs s) j ↔
      G.Compatible A s (F xs s) j ∧ G.Compatible B s (H xs s) j := by
  classical
  constructor
  · intro ok
    constructor
    · intro a ha
      simpa [unionStrategy,ha] using ok a (.inl ha)
    · intro a hb
      by_cases ha : A a
      · exact (by simpa [unionStrategy,ha] using ok a (.inl ha) : j a = F xs s a ha).trans
          (agree a ha hb)
      · simpa [unionStrategy,ha] using ok a (.inr hb)
  · rintro ⟨left,right⟩ a hab
    by_cases ha : A a
    · simpa [unionStrategy,ha] using left a ha
    · simpa [unionStrategy,ha] using right a (hab.resolve_left ha)

theorem outcome_union_implies (F : G.Strategy A) (H : G.Strategy B)
    (agree : ∀ xs s a ha hb, F xs s a ha = H xs s a hb) {r path}
    (out : G.Outcome _ r (G.unionStrategy F H) path) :
    G.Outcome A r F path ∧ G.Outcome B r H path := by
  have step (i : Nat) : G.moveOutcome A (path i) (F (past path i) (path i)) (path (i+1)) ∧
      G.moveOutcome B (path i) (H (past path i) (path i)) (path (i+1)) := by
    obtain ⟨j,ok,eq⟩ := out.2 i
    have both := (G.compatible_union_iff F H _ _ (agree _ _) j).mp ok
    exact ⟨⟨j,both.1,eq⟩, ⟨j,both.2,eq⟩⟩
  exact ⟨⟨out.1,fun i => (step i).1⟩, ⟨out.1,fun i => (step i).2⟩⟩

/-- The converse holds on a play when its observed transitions determine the
profile. The uniqueness assumption is needed only along this play. -/
theorem outcome_union_iff_of_unique_profiles (F : G.Strategy A) (H : G.Strategy B)
    (agree : ∀ xs s a ha hb, F xs s a ha = H xs s a hb) {r} (path : Nat → State)
    (unique : ∀ i j k, G.next (path i) j = path (i+1) → G.next (path i) k = path (i+1) → j = k) :
    G.Outcome _ r (G.unionStrategy F H) path ↔ G.Outcome A r F path ∧ G.Outcome B r H path := by
  refine ⟨G.outcome_union_implies F H agree, ?_⟩
  rintro ⟨outF,outH⟩
  refine ⟨outF.1, fun i => ?_⟩
  obtain ⟨j,hj,step⟩ := outF.2 i
  obtain ⟨k,hk,step'⟩ := outH.2 i
  obtain rfl := unique i j k step step'
  exact ⟨j,(G.compatible_union_iff F H _ _ (agree _ _) j).mpr ⟨hj,hk⟩,step⟩

end ATL.Game

namespace ATL.Model
variable {Agent State Atom : Type} (M : Model Agent State Atom)

/-- Superadditivity for arbitrary state-path objectives and disjoint coalitions. -/
theorem enforces_superadditive {A B : Agent → Prop} (disjoint : ∀ a, A a → B a → False)
    {r : State} {P Q : (Nat → State) → Prop} (left : M.Enforces A r P) (right : M.Enforces B r Q) :
    M.Enforces (fun a => A a ∨ B a) r (fun path => P path ∧ Q path) := by
  obtain ⟨F, winsF⟩ := left
  obtain ⟨H, winsH⟩ := right
  refine ⟨M.unionStrategy F H, fun path out => ?_⟩
  have both := M.outcome_union_implies F H (fun _ _ a ha hb => (disjoint a ha hb).elim) out
  exact ⟨winsF path both.1, winsH path both.2⟩

/-- Opposite path objectives cannot both be enforced by disjoint coalitions. -/
theorem enforces_incompatible {A B : Agent → Prop} (disjoint : ∀ a, A a → B a → False)
    {r : State} {P : (Nat → State) → Prop} (win : M.Enforces A r P) :
    ¬ M.Enforces B r (fun path => ¬ P path) := by
  intro contrary
  obtain ⟨F, wins⟩ := M.enforces_superadditive disjoint win contrary
  obtain ⟨path,out⟩ := M.outcome_nonempty _ r F
  exact (wins path out).2 (wins path out).1

end ATL.Model
