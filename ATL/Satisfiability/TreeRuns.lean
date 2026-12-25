import ATL.Satisfiability.TreeTransition

/-! GvD06, Definition 48. A run is given by an occurrence graph.
Unfold edges from the root to read the run tree. Multiple copies at the
same input address can make different choices. Only the input letter
is shared. Finite branches have no extra acceptance condition. -/
namespace ATL.TreeAutomaton
variable {n k p : Nat}

/-- The finite state list for a root formula, with both polarities. -/
def states (f : Form n p) := (parts f).flatMap fun g => [(false, g), (true, g)]

theorem states_length (f : Form n p) : (states f).length = 2 * f.nodeCount := by
  suffices ∀ xs : List (Form n p),
      (xs.flatMap fun g => [(false, g), (true, g)]).length = 2 * xs.length by
    rw [states, this, length_parts]
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, Nat.mul_succ]

/-- Every edge selected for a request advances by the specified direction.
A request set may be empty. Only proper descent and same-sign temporal
repetition are needed, since Boolean clauses unfold at the current letter. -/
structure Run (V : Tree n k p) (b : Bool) (root : Form n p) where
  Node : Type
  start : Node
  addr : Node → Addr n k
  sign : Node → Bool
  form : Node → Form n p
  edge : Node → Node → Prop
  initial : addr start = [] ∧ sign start = b ∧ form start = root
  bound : ∀ x, form x ∈ parts root
  descent : ∀ x y, edge x y →
    (form y).nodeCount < (form x).nodeCount ∨ (form y = form x ∧ sign y = sign x)
  legal : ∀ x, delta (V (addr x)) (fun d c g =>
    ∃ y, edge x y ∧ addr y = d :: addr x ∧ sign y = c ∧ form y = g) (sign x) (form x)

variable {V : Tree n k p} {b : Bool} {f : Form n p}

def Run.Buchi (r : Run V b f) : Prop :=
  ∀ u : Nat → r.Node, u 0 = r.start → (∀ i, r.edge (u i) (u (i+1))) →
    ∀ i, ∃ j, i ≤ j ∧ invariant (r.sign (u j)) (r.form (u j))

def Accepts (V : Tree n k p) (b : Bool) (f : Form n p) : Prop :=
  ∃ r : Run V b f, r.Buchi

theorem least {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases lower : ∃ m, m < n ∧ P m
    · obtain ⟨m, lt, hm⟩ := lower
      exact ih m lt hm
    · exact ⟨n, hn, fun m hm => Nat.le_of_not_gt fun lt => lower ⟨m, lt, hm⟩⟩

/-- An infinite thread eventually keeps one signed state. -/
theorem Run.stable (r : Run V b f) (u : Nat → r.Node)
    (edges : ∀ i, r.edge (u i) (u (i+1))) :
    ∃ i, ∀ j, i ≤ j → r.form (u j) = r.form (u i) ∧ r.sign (u j) = r.sign (u i) := by
  obtain ⟨m, ⟨i, hi⟩, min⟩ := least (P := fun m => ∃ i, (r.form (u i)).nodeCount = m)
    ⟨_, 0, rfl⟩
  refine ⟨i, fun j le => ?_⟩
  induction le with
  | refl => exact ⟨rfl, rfl⟩
  | @step j _ ih =>
    rcases r.descent _ _ (edges j) with lt | ⟨e, d⟩
    · rw [ih.1, hi] at lt
      exact (Nat.not_lt_of_ge (min _ ⟨j+1, rfl⟩) lt).elim
    · exact ⟨e.trans ih.1, d.trans ih.2⟩

/-- Chase a clash through two runs. Their common input branch eventually
stabilizes at opposite signs, which cannot both be invariant. -/
theorem disjoint (pos : Accepts V b f) (neg : Accepts V (!b) f) : False := by
  obtain ⟨r, hr⟩ := pos
  obtain ⟨t, ht⟩ := neg
  let Pair := {z : r.Node × t.Node // t.addr z.2 = r.addr z.1 ∧
    t.sign z.2 = !(r.sign z.1) ∧ t.form z.2 = r.form z.1}
  let first : Pair := ⟨(r.start, t.start), by simp [r.initial, t.initial]⟩
  have advance (z : Pair) : ∃ w : Pair, r.edge z.val.1 w.val.1 ∧ t.edge z.val.2 w.val.2 := by
    obtain ⟨⟨x, y⟩, addr, sign, form⟩ := z
    have right := t.legal y
    dsimp at addr sign form
    rw [addr, sign, form] at right
    obtain ⟨d, c, g, ⟨a, ha, ea, ca, ga⟩, ⟨b', hb, eb, cb, gb⟩⟩ := clash (r.legal x) right
    exact ⟨⟨(a, b'), eb.trans ea.symm, by simp [ca, cb], gb.trans ga.symm⟩, ha, hb⟩
  let u : Nat → Pair := Nat.rec first fun _ z => (advance z).choose
  let x := fun i => (u i).val.1
  let y := fun i => (u i).val.2
  have ex (i) : r.edge (x i) (x (i+1)) := (advance (u i)).choose_spec.1
  have ey (i) : t.edge (y i) (y (i+1)) := (advance (u i)).choose_spec.2
  obtain ⟨i, stable⟩ := r.stable x ex
  obtain ⟨j, hj, yes⟩ := hr x rfl ex i
  obtain ⟨l, hl, no⟩ := ht y rfl ey i
  have dual : invariant (!(r.sign (x l))) (r.form (x l)) := by
    have eq : t.sign (y l) = !(r.sign (x l)) := (u l).property.2.1
    have ef : t.form (y l) = r.form (x l) := (u l).property.2.2
    rwa [eq, ef] at no
  rw [(stable j hj).1, (stable j hj).2] at yes
  rw [(stable l hl).1, (stable l hl).2] at dual
  exact opposite yes dual

end ATL.TreeAutomaton
