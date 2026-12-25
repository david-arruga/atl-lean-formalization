import ATL.Util.List

/-! GvD06 Definitions 47–48. The finite positive transition formula
is in disjunctive normal form. Empty disjunction rejects, empty
conjunction succeeds. No complexity bound is assumed for this form. -/
namespace ATL.AlternatingTree

variable {X L Q : Type} {d : Nat}

abbrev Positive (X : Type) := List (List X)

def Satisfies (θ : Positive X) (Y : X → Prop) : Prop :=
  ∃ clause ∈ θ, ∀ z ∈ clause, Y z

/-- State representations may have a larger ambient type. Every state
used in an instruction, including the initial one, belongs to the list. -/
structure Machine (L Q : Type) (d : Nat) where
  alphabet : List L
  covers : ∀ a, a ∈ alphabet
  states : List Q
  start : Q
  initial : start ∈ states
  accepting : Q → Prop
  transition : Q → L → Positive (Fin d × Q)
  closed : ∀ q a, ∀ clause ∈ transition q a, ∀ z ∈ clause, z.2 ∈ states

/-- A graph presentation of a tree of occurrences. At each occurrence
one clause is chosen. Its members index the children. An empty clause
makes a leaf. Any satisfying superset can be pruned to the witnessing
clause, preserving universal path acceptance. Distinct states sharing
a direction give distinct instructions. -/
structure Run (M : Machine L Q d) (V : List (Fin d) → L) where
  Node : Type
  root : Node
  addr : Node → List (Fin d)
  label : Node → Q
  initial : addr root = [] ∧ label root = M.start
  valid : ∀ x, label x ∈ M.states
  pick : Node → List (Fin d × Q)
  legal : ∀ x, pick x ∈ M.transition (label x) (V (addr x))
  child : ∀ x z, z ∈ pick x → Node
  follows : ∀ x z h, addr (child x z h) = z.1 :: addr x ∧ label (child x z h) = z.2

variable {M : Machine L Q d} {V : List (Fin d) → L}

def Run.edge (r : Run M V) (x y : r.Node) : Prop :=
  ∃ z, ∃ h : z ∈ r.pick x, r.child x z h = y

def Run.Buchi (r : Run M V) : Prop :=
  ∀ u : Nat → r.Node, u 0 = r.root → (∀ i, r.edge (u i) (u (i+1))) →
    ∀ i, ∃ j, i ≤ j ∧ M.accepting (r.label (u j))

def Machine.Accepts (M : Machine L Q d) (V : List (Fin d) → L) : Prop :=
  ∃ r : Run M V, r.Buchi

/-- Compile a positive function by its true rows over a finite domain. -/
noncomputable def compile (xs : List X) (P : (X → Prop) → Prop) : Positive X :=
  open Classical in (subsets xs).filter fun ys => decide (P (· ∈ ys))

theorem mem_compile {xs ys : List X} {P : (X → Prop) → Prop} :
    ys ∈ compile xs P ↔ ys ∈ subsets xs ∧ P (· ∈ ys) := by
  classical
  simp [compile]

theorem compile_spec (xs : List X) (P : (X → Prop) → Prop)
    (mono : ∀ R T, (∀ z, R z → T z) → P R → P T) (Y : X → Prop) :
    Satisfies (compile xs P) Y ↔ P (fun z => z ∈ xs ∧ Y z) := by
  classical
  constructor
  · rintro ⟨cl, mem, sub⟩
    obtain ⟨h, p⟩ := mem_compile.mp mem
    exact mono _ _ (fun z hz => ⟨subset_of_mem_subsets h z hz, sub z hz⟩) p
  · intro h
    let ys := xs.filter fun z => decide (Y z)
    refine ⟨ys, mem_compile.mpr ⟨filter_mem_subsets .., ?_⟩, ?_⟩
    · exact mono _ _ (fun z hz => by simpa [ys] using hz) h
    · intro z hz
      exact of_decide_eq_true (List.mem_filter.mp hz).2

/-- The state-based formulation of Büchi acceptance in Definition 48.
A finite union of bounded sets of visit times is bounded. -/
theorem recurring_iff (xs : List Q) (P : Q → Prop) (u : Nat → Q) :
    (∀ i, ∃ j, i ≤ j ∧ u j ∈ xs ∧ P (u j)) ↔
      ∃ q ∈ xs, P q ∧ ∀ i, ∃ j, i ≤ j ∧ u j = q := by
  classical
  constructor
  · intro often
    induction xs with
    | nil =>
      obtain ⟨_, _, h, _⟩ := often 0
      contradiction
    | cons q qs ih =>
      by_cases good : P q ∧ ∀ i, ∃ j, i ≤ j ∧ u j = q
      · exact ⟨q, .head _, good⟩
      have tail : ∀ i, ∃ j, i ≤ j ∧ u j ∈ qs ∧ P (u j) := by
        intro i
        by_cases hit : P q
        · obtain ⟨l, last⟩ := Classical.not_forall.mp (fun h => good ⟨hit, h⟩)
          obtain ⟨j, le, mem, win⟩ := often (max i l)
          exact ⟨j, by omega, (List.mem_cons.mp mem).resolve_left
            (fun eq => last ⟨j, by omega, eq⟩), win⟩
        · obtain ⟨j, le, mem, win⟩ := often i
          exact ⟨j, le, (List.mem_cons.mp mem).resolve_left (fun eq => hit (eq ▸ win)), win⟩
      obtain ⟨a, mem, h⟩ := ih tail
      exact ⟨a, .tail _ mem, h⟩
  · rintro ⟨q, mem, win, visit⟩ i
    obtain ⟨j, le, eq⟩ := visit i
    exact ⟨j, le, eq.symm ▸ mem, eq.symm ▸ win⟩

theorem Run.buchi_iff (r : Run M V) :
    r.Buchi ↔ ∀ u : Nat → r.Node, u 0 = r.root → (∀ i, r.edge (u i) (u (i+1))) →
      ∃ q ∈ M.states, M.accepting q ∧ ∀ i, ∃ j, i ≤ j ∧ r.label (u j) = q := by
  constructor
  · intro h u start edges
    apply (recurring_iff M.states M.accepting (r.label ∘ u)).mp
    intro i
    obtain ⟨j, le, win⟩ := h u start edges i
    exact ⟨j, le, r.valid _, win⟩
  · intro h u start edges i
    obtain ⟨j, le, _, win⟩ :=
      (recurring_iff M.states M.accepting (r.label ∘ u)).mpr (h u start edges) i
    exact ⟨j, le, win⟩

/-- An arbitrary satisfying set of direction-state pairs, rather than a
single clause. An edge selects an occurrence witnessing each request. -/
structure Expansion (M : Machine L Q d) (V : List (Fin d) → L) where
  Node : Type
  root : Node
  addr : Node → List (Fin d)
  label : Node → Q
  initial : addr root = [] ∧ label root = M.start
  valid : ∀ x, label x ∈ M.states
  edge : Node → Node → Prop
  legal : ∀ x, Satisfies (M.transition (label x) (V (addr x)))
    (fun z => ∃ y, edge x y ∧ addr y = z.1 :: addr x ∧ label y = z.2)

def Expansion.Buchi (r : Expansion M V) : Prop :=
  ∀ u : Nat → r.Node, u 0 = r.root → (∀ i, r.edge (u i) (u (i+1))) →
    ∀ i, ∃ j, i ≤ j ∧ M.accepting (r.label (u j))

/-- Pruning to a clause preserves universal acceptance of infinite branches.
Conversely the clause already satisfies the positive formula. -/
theorem expansion_iff : (∃ r : Expansion M V, r.Buchi) ↔ M.Accepts V := by
  constructor
  · rintro ⟨r, hr⟩
    let pick := fun x => (r.legal x).choose
    let t : Run M V := {
      Node := r.Node
      root := r.root
      addr := r.addr
      label := r.label
      initial := r.initial
      valid := r.valid
      pick := pick
      legal := fun x => (r.legal x).choose_spec.1
      child := fun x z h => ((r.legal x).choose_spec.2 z h).choose
      follows := fun x z h => ((r.legal x).choose_spec.2 z h).choose_spec.2 }
    refine ⟨t, fun u start edges => hr u start ?_⟩
    intro i
    obtain ⟨z, hz, eq⟩ := edges i
    rw [← eq]
    exact ((r.legal _).choose_spec.2 z hz).choose_spec.1
  · rintro ⟨r, hr⟩
    exact ⟨{ Node := r.Node
             root := r.root
             addr := r.addr
             label := r.label
             initial := r.initial
             valid := r.valid
             edge := r.edge
             legal := fun x => ⟨r.pick x, r.legal x, fun z hz =>
               ⟨r.child x z hz, ⟨z, hz, rfl⟩, r.follows x z hz⟩⟩ }, hr⟩

end ATL.AlternatingTree
