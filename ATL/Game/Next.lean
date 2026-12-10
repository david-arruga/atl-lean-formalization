import ATL.Game.Basic

/-!
The one-step strategic modality of Alur, Henzinger and Kupferman (2002), §3.2.
A nonempty state history is represented by its earlier states (chronological
order) and its last state. Coalition strategies may depend on the entire history.
-/
namespace ATL.Game

variable {Agent State : Type} (G : ATL.Game Agent State)

/-- A pure, perfect-information strategy of the coalition on all nonempty histories. -/
abbrev Strategy (C : Agent → Prop) :=
  List State → (s : State) → G.CoalitionMove C s

/-- States visited strictly before time n. -/
def past (path : Nat → State) : Nat → List State
  | 0 => []
  | n + 1 => past path n ++ [path n]

theorem past_length {S : Type} (path : Nat → S) (i : Nat) : (past path i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [past, ih]

/-- Every step of the infinite path can be produced while respecting F. -/
def Outcome (C : Agent → Prop) (s : State) (F : G.Strategy C) (path : Nat → State) : Prop :=
  path 0 = s ∧ ∀ n, G.moveOutcome C (path n) (F (past path n) (path n)) (path (n + 1))

/-- A positional coalition strategy selects its joint move from the current state. -/
abbrev PositionalStrategy (C : Agent → Prop) := (s : State) → G.CoalitionMove C s

/-- The first step follows the strategy's move on the singleton history. -/
theorem outcome_first {C : Agent → Prop} {s : State} {F : G.Strategy C}
    {path : Nat → State} (h : G.Outcome C s F path) :
    G.moveOutcome C s (F [] s) (path 1) := by
  obtain ⟨hstart, hsteps⟩ := h
  subst s
  exact hsteps 0

/-- Every successor allowed by the initial move occurs on a full compatible path.
Fix that successor first, then recursively choose a legal continuation. -/
theorem extend_first {C : Agent → Prop} {s t : State} (F : G.Strategy C)
    (ht : G.moveOutcome C s (F [] s) t) :
    ∃ path, G.Outcome C s F path ∧ path 1 = t := by
  classical
  let nextState (xs : List State) (v : State) :=
    Classical.choose (G.moveOutcome_nonempty C v (F xs v))
  have nextState_spec (xs : List State) (v : State) :
      G.moveOutcome C v (F xs v) (nextState xs v) :=
    Classical.choose_spec (G.moveOutcome_nonempty C v (F xs v))
  let trace : Nat → List State × State := Nat.rec ([s], t) fun _ h =>
    (h.1 ++ [h.2], nextState h.1 h.2)
  let path : Nat → State
    | 0 => s
    | n + 1 => (trace n).2
  have history_eq (n : Nat) : past path (n + 1) = (trace n).1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change past path (n + 1) ++ [(trace n).2] = (trace n).1 ++ [(trace n).2]
      rw [ih]
  refine ⟨path, ⟨rfl, ?_⟩, rfl⟩
  intro n
  cases n with
  | zero => exact ht
  | succ n =>
    rw [history_eq]
    exact nextState_spec (trace n).1 (trace n).2

/-- A strategy always admits an infinite outcome from the evaluation state. -/
theorem outcome_nonempty (C : Agent → Prop) (s : State) (F : G.Strategy C) :
    ∃ path, G.Outcome C s F path := by
  obtain ⟨t, ht⟩ := G.moveOutcome_nonempty C s (F [] s)
  obtain ⟨path, hp, _⟩ := G.extend_first F ht
  exact ⟨path, hp⟩

/-- One positional strategy wins next-time from every state in the
controllable predecessor of the target. -/
theorem next_positional (C : Agent → Prop) (T : State → Prop) :
    ∃ move : G.PositionalStrategy C, ∀ s, G.cpre C T s →
      ∀ path, G.Outcome C s (fun _ => move) path → T (path 1) := by
  classical
  let move (s : State) : G.CoalitionMove C s := if h : G.cpre C T s then h.choose
    else fun a _ => Classical.choice (G.actionNonempty s a)
  refine ⟨move, fun s hs path out => ?_⟩
  obtain ⟨j, hj, step⟩ := G.outcome_first out
  exact step ▸ hs.choose_spec j (by simpa only [move, dif_pos hs] using hj)

/-- A coalition can force a target at time 1 along all compatible paths exactly
when one local coalition move forces all its joint completions into the target.
The target can be the truth set of any ATL state formula. -/
theorem strategic_next_iff_cpre (C : Agent → Prop) (s : State) (T : State → Prop) :
    (∃ F : G.Strategy C, ∀ path, G.Outcome C s F path → T (path 1)) ↔ G.cpre C T s := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨F [] s, ?_⟩
    intro j hj
    obtain ⟨path, hp, h1⟩ := G.extend_first F (t := G.next s j) ⟨j, hj, rfl⟩
    exact h1 ▸ hF path hp
  · intro hs
    obtain ⟨move, wins⟩ := G.next_positional C T
    exact ⟨fun _ => move, wins s hs⟩

end ATL.Game
