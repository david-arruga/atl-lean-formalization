import ATL.Semantics

/-!
One-step coalition laws for deterministic concurrent games. Coalition
membership and targets are predicates. The proofs use legal action profiles
and place no finiteness assumptions on the game.
-/
namespace ATL.Game

variable {Agent State : Type} (G : ATL.Game Agent State)

/-- Every coalition can ensure the full target. -/
theorem cpre_true (C : Agent → Prop) (s : State) : G.cpre C (fun _ => True) s :=
  ⟨fun a _ => Classical.choice (G.actionNonempty s a), fun _ _ => trivial⟩

/-- A legal move always has a completion, so the empty target is unattainable. -/
theorem not_cpre_false (C : Agent → Prop) (s : State) : ¬ G.cpre C (fun _ => False) s := by
  rintro ⟨m, hm⟩
  obtain ⟨j, hj⟩ := G.exists_completion C s m
  exact hm j hj

/-- A larger coalition can preserve the original members' choices. -/
theorem cpre_coalition_mono {A B : Agent → Prop} (subset : ∀ a, A a → B a)
    {P : State → Prop} {s : State} (h : G.cpre A P s) : G.cpre B P s := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨j, hj⟩ := G.exists_completion A s m
  refine ⟨fun a _ => j a, fun k hk => hm k ?_⟩
  exact fun a ha => (hk a (subset a ha)).trans (hj a ha)

/-- Disjoint coalitions can enforce the intersection by combining their moves. -/
theorem cpre_superadditive {A B : Agent → Prop} (disjoint : ∀ a, A a → B a → False)
    {P Q : State → Prop} {s : State} (hA : G.cpre A P s) (hB : G.cpre B Q s) :
    G.cpre (fun a => A a ∨ B a) (fun t => P t ∧ Q t) s := by
  classical
  obtain ⟨m, hm⟩ := hA
  obtain ⟨n, hn⟩ := hB
  let both : G.CoalitionMove (fun a => A a ∨ B a) s := fun a hab =>
    if ha : A a then m a ha else n a (hab.resolve_left ha)
  refine ⟨both, fun j hj => ⟨hm j ?_, hn j ?_⟩⟩
  · intro a ha
    simpa [both, ha] using hj a (.inl ha)
  · intro a hb
    have ha : ¬ A a := fun h => disjoint a h hb
    simpa [both, ha] using hj a (.inr hb)

/-- Complementary coalitions cannot simultaneously enforce opposite targets. -/
theorem cpre_regular {A : Agent → Prop} {P : State → Prop} {s : State}
    (h : G.cpre A P s) : ¬ G.cpre (fun a => ¬ A a) (fun t => ¬ P t) s := by
  intro hc
  have both := G.cpre_superadditive (fun _ ha hna => hna ha) h hc
  exact G.not_cpre_false _ s (G.cpre_mono _ (fun _ ht => ht.2 ht.1) both)

/-- In the dual modality each proposed coalition move admits a compatible
response reaching P. The response may depend on the proposal. -/
theorem not_cpre_compl_iff_responses (A : Agent → Prop) (P : State → Prop) (s : State) :
    (¬ G.cpre A (fun t => ¬ P t) s) ↔
      ∀ m : G.CoalitionMove A s, ∃ j, G.Compatible A s m j ∧ P (G.next s j) := by
  classical
  constructor
  · intro h m
    apply Classical.byContradiction
    exact fun none => h ⟨m, fun j hj hp => none ⟨j, hj, hp⟩⟩
  · rintro responses ⟨m, hm⟩
    obtain ⟨j, hj, hp⟩ := responses m
    exact hm j hj hp

/-- The grand coalition and the empty coalition satisfy exact one-step duality. -/
theorem cpre_all_iff_not_empty_compl (P : State → Prop) (s : State) :
    G.cpre (fun _ => True) P s ↔ ¬ G.cpre (fun _ => False) (fun t => ¬ P t) s := by
  classical
  rw [G.cpre_all_iff, G.cpre_empty_iff]
  simp

end ATL.Game

namespace ATL.Model

variable {Agent State Atom : Type} (M : ATL.Model Agent State Atom)

/-- The derived connective has the usual truth condition. -/
@[simp] theorem satisfies_conj (φ ψ : ATL.Formula Agent Atom) (s : State) :
    M.Satisfies (.conj φ ψ) s ↔ M.Satisfies φ s ∧ M.Satisfies ψ s := by
  classical
  change ¬ (¬ _ ∨ ¬ _) ↔ _
  simp

/-- Inclusion of coalitions preserves a next-step guarantee. -/
theorem satisfies_next_coalition_mono {A B : Agent → Prop} (subset : ∀ a, A a → B a)
    {φ : ATL.Formula Agent Atom} {s : State} (h : M.Satisfies (.next A φ) s) :
    M.Satisfies (.next B φ) s :=
  (M.satisfies_next_iff_cpre ..).mpr
    (M.cpre_coalition_mono subset ((M.satisfies_next_iff_cpre ..).mp h))

/-- The one-step superadditivity schema for disjoint coalitions. -/
theorem satisfies_next_superadditive {A B : Agent → Prop} (disjoint : ∀ a, A a → B a → False)
    {φ ψ : ATL.Formula Agent Atom} {s : State}
    (hA : M.Satisfies (.next A φ) s) (hB : M.Satisfies (.next B ψ) s) :
    M.Satisfies (.next (fun a => A a ∨ B a) (.conj φ ψ)) s := by
  rw [M.satisfies_next_iff_cpre] at hA hB ⊢
  exact M.cpre_mono _ (fun t => (M.satisfies_conj φ ψ t).mpr) (M.cpre_superadditive disjoint hA hB)

/-- One coalition's ability implies the complementary coalition's inability
to force the negated formula at the next state (AHK 2002, §3.2). -/
theorem satisfies_next_regular {A : Agent → Prop} {φ : ATL.Formula Agent Atom} {s : State}
    (h : M.Satisfies (.next A φ) s) : ¬ M.Satisfies (.next (fun a => ¬ A a) (.neg φ)) s := by
  rw [M.satisfies_next_iff_cpre] at h ⊢
  exact M.cpre_regular h

end ATL.Model
