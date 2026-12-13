import ATL.Semantics

/-!
Safety as a greatest fixed point. The proof uses the universal property
under inclusion of state predicates. It works for arbitrary state spaces.
-/
namespace ATL.Game

variable {Agent State : Type} (G : ATL.Game Agent State)

/-- States where one strategy keeps P true along all outcomes. -/
def safe (C : Agent → Prop) (P : State → Prop) (s : State) : Prop :=
  ∃ F : G.Strategy C, ∀ path, G.Outcome C s F path → ∀ n, P (path n)

/-- Prepending one state prefixes the chronological history by that state. -/
private theorem past_prepend (s : State) (path : Nat → State) (n : Nat) :
    past (Nat.casesOn · s path) (n + 1) = s :: past path n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change past (Nat.casesOn · s path) (n + 1) ++ [path n] = s :: (past path n ++ [path n])
    rw [ih]
    rfl

/-- Every outcome of the residual strategy extends to an outcome from s. -/
theorem outcome_prepend {C : Agent → Prop} {s t : State} (F : G.Strategy C)
    (ht : G.moveOutcome C s (F [] s) t) {path : Nat → State}
    (hp : G.Outcome C t (fun xs => F (s :: xs)) path) :
    G.Outcome C s F (Nat.casesOn · s path) := by
  refine ⟨rfl, ?_⟩
  intro n
  cases n with
  | zero =>
    change G.moveOutcome C s (F [] s) (path 0)
    rwa [hp.1]
  | succ n =>
    rw [past_prepend]
    exact hp.2 n

/-- Safety today supplies a move all of whose successors are again safe. -/
theorem safe_postfixed {C : Agent → Prop} {P : State → Prop} {s : State}
    (hs : G.safe C P s) : P s ∧ G.cpre C (G.safe C P) s := by
  obtain ⟨F, hF⟩ := hs
  obtain ⟨path, hp⟩ := G.outcome_nonempty C s F
  refine ⟨hp.1 ▸ hF path hp 0, F [] s, ?_⟩
  intro j hj
  refine ⟨fun xs => F (s :: xs), ?_⟩
  intro tail htail n
  exact hF _ (G.outcome_prepend F ⟨j, hj, rfl⟩ htail) (n + 1)

/-- An invariant contained in P yields a single positional choice of moves
that wins from each state in the invariant. -/
theorem invariant_positional (C : Agent → Prop) (P I : State → Prop)
    (hI : ∀ s, I s → P s ∧ G.cpre C I s) :
    ∃ move : G.PositionalStrategy C, ∀ s, I s →
      ∀ path, G.Outcome C s (fun _ => move) path → ∀ n, P (path n) := by
  classical
  let move (v : State) : G.CoalitionMove C v :=
    if h : I v then Classical.choose (hI v h).2
    else fun a _ => Classical.choice (G.actionNonempty v a)
  have closed (v : State) (hv : I v) (t : State) (ht : G.moveOutcome C v (move v) t) : I t := by
    obtain ⟨j, hj, rfl⟩ := ht
    apply Classical.choose_spec (hI v hv).2 j
    simpa only [move, dif_pos hv] using hj
  refine ⟨move, ?_⟩
  intro s hs path hp n
  apply (hI (path n) _).1
  induction n with
  | zero => exact hp.1.symm ▸ hs
  | succ n ih => exact closed (path n) ih _ (hp.2 n)

theorem safe_of_invariant (C : Agent → Prop) (P I : State → Prop)
    (hI : ∀ s, I s → P s ∧ G.cpre C I s) : ∀ s, I s → G.safe C P s := by
  obtain ⟨move, wins⟩ := G.invariant_positional C P I hI
  exact fun s hs => ⟨fun _ => move, wins s hs⟩

/-- Safety is a fixed point of Y ↦ P ∩ CPre(Y). -/
theorem safe_unfold (C : Agent → Prop) (P : State → Prop) (s : State) :
    G.safe C P s ↔ P s ∧ G.cpre C (G.safe C P) s := by
  refine ⟨G.safe_postfixed, ?_⟩
  apply G.safe_of_invariant C P (fun t => P t ∧ G.cpre C (G.safe C P) t)
  intro t ht
  exact ⟨ht.1, G.cpre_mono C (fun _ hw => G.safe_postfixed hw) ht.2⟩

end ATL.Game

namespace ATL.Model

/-- The truth set of ⟨⟨C⟩⟩Gφ is a fixed point and contains every post-fixed
point of Y ↦ ⟦φ⟧ ∩ CPre(Y), hence is its greatest fixed point. -/
theorem satisfies_always_greatest {Agent State Atom : Type} (M : ATL.Model Agent State Atom)
    (C : Agent → Prop) (φ : ATL.Formula Agent Atom) :
    (∀ s, M.Satisfies (.always C φ) s ↔
      M.Satisfies φ s ∧ M.cpre C (M.Satisfies (.always C φ)) s) ∧
    (∀ I : State → Prop, (∀ s, I s → M.Satisfies φ s ∧ M.cpre C I s) →
      ∀ s, I s → M.Satisfies (.always C φ) s) :=
  ⟨M.safe_unfold C (M.Satisfies φ), M.safe_of_invariant C (M.Satisfies φ)⟩

/-- A common strategy for the implication and antecedent suffices. -/
theorem always_mp_shared {Agent State Atom : Type} (M : Model Agent State Atom)
    {A : Agent → Prop} {s : State} {p q : Formula Agent Atom} (F : M.Strategy A)
    (imp : ∀ u, M.Outcome A s F u → ∀ i, M.Satisfies (.imp p q) (u i))
    (antecedent : ∀ u, M.Outcome A s F u → ∀ i, M.Satisfies p (u i)) :
    M.Satisfies (.always A q) s :=
  ⟨F, fun u hu i => (M.satisfies_imp ..).mp (imp u hu i) (antecedent u hu i)⟩

/-- An empty-coalition implication holds on all outcomes of the strategy
witnessing the antecedent, so that same strategy ensures the consequent. -/
theorem always_mp_of_empty {Agent State Atom : Type} (M : Model Agent State Atom)
    {A : Agent → Prop} {s : State} {p q : Formula Agent Atom}
    (imp : M.Satisfies (.always (fun _ => False) (.imp p q)) s)
    (antecedent : M.Satisfies (.always A p) s) :
    M.Satisfies (.always A q) s := by
  obtain ⟨F, allP⟩ := antecedent
  obtain ⟨E, allImp⟩ := imp
  refine M.always_mp_shared F (fun u hu => allImp u ?_) allP
  refine ⟨hu.1, fun i => ?_⟩
  obtain ⟨j, _, step⟩ := hu.2 i
  exact ⟨j, fun _ h => h.elim, step⟩

end ATL.Model
