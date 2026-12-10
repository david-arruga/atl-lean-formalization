import ATL.Semantics

/-! CTL on the underlying transition graph of a concurrent model.
The quantifiers are interpreted on infinite graph paths before translation
to the empty and grand coalitions (Alur, Henzinger and Kupferman, 2002). -/
namespace ATL

namespace Game
variable {Agent State : Type} (G : Game Agent State)

/-- An edge in the transition graph, forgetting who controls the moves. -/
def Edge (s t : State) := ∃ j, G.next s j = t

end Game

namespace CTL

def PathFrom {State : Type} (edge : State → State → Prop) (s : State) (path : Nat → State) :=
  path 0 = s ∧ ∀ i, edge (path i) (path (i+1))

inductive Quantifier where
  | all
  | somePath

def Quantifier.holds {State : Type} (edge : State → State → Prop) (s : State)
    (P : (Nat → State) → Prop) : Quantifier → Prop
  | .all => ∀ path, PathFrom edge s path → P path
  | .somePath => ∃ path, PathFrom edge s path ∧ P path

def Quantifier.coalition {Agent : Type} : Quantifier → Agent → Prop
  | .all => fun _ => False
  | .somePath => fun _ => True

inductive Formula (Atom : Type) where
  | atom (p : Atom)
  | neg (f : Formula Atom)
  | disj (f g : Formula Atom)
  | next (q : Quantifier) (f : Formula Atom)
  | always (q : Quantifier) (f : Formula Atom)
  | until (q : Quantifier) (f g : Formula Atom)

def Formula.Satisfies {State Atom : Type} (edge : State → State → Prop) (label : State → Atom → Prop) :
    Formula Atom → State → Prop
  | .atom p, s => label s p
  | .neg f, s => ¬ f.Satisfies edge label s
  | .disj f g, s => f.Satisfies edge label s ∨ g.Satisfies edge label s
  | .next q f, s => q.holds edge s fun path => f.Satisfies edge label (path 1)
  | .always q f, s => q.holds edge s fun path => ∀ i, f.Satisfies edge label (path i)
  | .until q f g, s => q.holds edge s fun path =>
      ∃ i, g.Satisfies edge label (path i) ∧ ∀ j < i, f.Satisfies edge label (path j)

def Formula.toATL {Agent Atom : Type} : Formula Atom → ATL.Formula Agent Atom
  | .atom p => .atom p
  | .neg f => .neg f.toATL
  | .disj f g => .disj f.toATL g.toATL
  | .next q f => .next q.coalition f.toATL
  | .always q f => .always q.coalition f.toATL
  | .until q f g => .until q.coalition f.toATL g.toATL

end CTL

namespace Game
variable {Agent State : Type} (G : Game Agent State)

theorem pathFrom_of_outcome {C s F path} (h : G.Outcome C s F path) : CTL.PathFrom G.Edge s path :=
  ⟨h.1, fun i => by obtain ⟨j, _, step⟩ := h.2 i; exact ⟨j, step⟩⟩

/-- Each graph path is the unique outcome of some grand-coalition strategy.
The history length distinguishes different visits to the same state. -/
theorem grand_strategy_for_path {s path} (h : CTL.PathFrom G.Edge s path) :
    ∃ F : G.Strategy (fun _ => True), ∀ v, G.Outcome (fun _ => True) s F v ↔ v = path := by
  classical
  let move (i : Nat) (t : State) : (a : Agent) → G.Action t a :=
    if e : G.Edge t (path (i+1)) then e.choose else fun a => Classical.choice (G.actionNonempty t a)
  have step (i : Nat) : G.next (path i) (move i (path i)) = path (i+1) := by
    simpa only [move, dif_pos (h.2 i)] using (h.2 i).choose_spec
  let F : G.Strategy (fun _ => True) := fun past t a _ => move past.length t a
  refine ⟨F, fun v => ⟨?_, ?_⟩⟩
  · intro out
    funext i
    induction i with
    | zero => exact out.1.trans h.1.symm
    | succ i ih =>
      obtain ⟨j, agree, eq⟩ := out.2 i
      have forced : j = move i (v i) := funext fun a => by simpa only [F, past_length] using agree a trivial
      rw [← eq, forced, ih, step]
  · rintro rfl
    refine ⟨h.1, fun i => ⟨move i (v i), ?_, step i⟩⟩
    intro a _
    simp only [F, past_length]

end Game

namespace Model
variable {Agent State Atom : Type} (M : Model Agent State Atom)

/-- Empty and grand coalitions quantify over graph paths, for any objective. -/
theorem enforces_iff_pathQuantifier (q : CTL.Quantifier) (s : State) (P : (Nat → State) → Prop) :
    M.Enforces q.coalition s P ↔ q.holds M.Edge s P := by
  cases q with
  | all =>
    constructor
    · rintro ⟨F, win⟩ path h
      apply win path
      refine ⟨h.1, fun i => ?_⟩
      obtain ⟨j, eq⟩ := h.2 i
      exact ⟨j, fun _ ha => False.elim ha, eq⟩
    · intro all
      exact ⟨fun _ _ _ ha => False.elim ha, fun path out => all path (M.pathFrom_of_outcome out)⟩
  | somePath =>
    constructor
    · rintro ⟨F, win⟩
      obtain ⟨v, out⟩ := M.outcome_nonempty _ _ F
      exact ⟨v, M.pathFrom_of_outcome out, win v out⟩
    · rintro ⟨path, h, yes⟩
      obtain ⟨F, unique⟩ := M.grand_strategy_for_path h
      exact ⟨F, fun v out => (unique v).mp out ▸ yes⟩

theorem satisfies_toATL (f : CTL.Formula Atom) :
    M.Satisfies f.toATL = f.Satisfies M.Edge M.label := by
  induction f with
  | atom => rfl
  | neg f ih => funext s; simp only [CTL.Formula.toATL, Satisfies, CTL.Formula.Satisfies, ih]
  | disj f g ih jh => funext s; simp only [CTL.Formula.toATL, Satisfies, CTL.Formula.Satisfies, ih, jh]
  | next q f ih | always q f ih =>
    funext s
    simp only [CTL.Formula.toATL, Satisfies, CTL.Formula.Satisfies, ih]
    exact propext (M.enforces_iff_pathQuantifier q s _)
  | «until» q f g ih jh =>
    funext s
    simp only [CTL.Formula.toATL, Satisfies, CTL.Formula.Satisfies, ih, jh]
    exact propext (M.enforces_iff_pathQuantifier q s _)

end Model
end ATL
