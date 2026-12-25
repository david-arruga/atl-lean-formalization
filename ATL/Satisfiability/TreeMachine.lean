import ATL.Satisfiability.AlternatingTree
import ATL.Satisfiability.TreeLanguage

/-! A finite alternating Büchi machine for the signed transition system.
The letter type is the powerset of the numbered proposition vocabulary.
The proof of language equality does not assume a bound on DNF size. -/
namespace ATL.TreeAutomaton
variable {n k p : Nat}

def alphabet (p : Nat) : List (Letter p) :=
  (subsets (List.finRange p)).map fun xs a => a ∈ xs

theorem covers (l : Letter p) : l ∈ alphabet p := by
  classical
  refine List.mem_map.mpr ⟨_, filter_mem_subsets (List.finRange p) (fun a => decide (l a)), ?_⟩
  funext a
  simp

abbrev State (n p : Nat) := Bool × Form n p
abbrev Slot (n k p : Nat) := Dir n k × State n p

theorem mem_states {g f : Form n p} {c : Bool} : (c, g) ∈ states f ↔ g ∈ parts f := by
  cases c <;> simp [states]

def slots (k : Nat) (f : Form n p) : List (Slot n k p) :=
  (List.finRange (k ^ n)).flatMap fun d => (states f).map (d, ·)

theorem mem_slots {z : Slot n k p} {f : Form n p} :
    z ∈ slots k f ↔ z.2 ∈ states f := by
  obtain ⟨d, z⟩ := z
  simp [slots]

def allowed (q : State n p) (z : Slot n k p) : Prop :=
  z.2.2.nodeCount < q.2.nodeCount ∨ z.2 = q

def row (q : State n p) (l : Letter p) (Y : Slot n k p → Prop) : Prop :=
  delta l (fun d c g => Y (d, c, g) ∧ allowed q (d, c, g)) q.1 q.2

theorem row_mono (q : State n p) (l : Letter p) (R T : Slot n k p → Prop)
    (sub : ∀ z, R z → T z) : row q l R → row q l T :=
  delta_mono fun _ _ _ _ h => ⟨sub _ h.1, h.2⟩

noncomputable def machine (k : Nat) (b : Bool) (f : Form n p) :
    AlternatingTree.Machine (Letter p) (State n p) (k ^ n) where
  alphabet := alphabet p
  covers := covers
  states := states f
  start := (b, f)
  initial := mem_states.mpr (self_mem _)
  accepting q := invariant q.1 q.2
  transition q l := AlternatingTree.compile (slots k f) (row q l)
  closed _ _ _ mem _ h := mem_slots.mp
    (subset_of_mem_subsets (AlternatingTree.mem_compile.mp mem).1 _ h)

theorem transition_spec (b : Bool) (f : Form n p) (q : State n p) (l : Letter p)
    (Y : Slot n k p → Prop) :
    AlternatingTree.Satisfies ((machine k b f).transition q l) Y ↔
      row q l (fun z => z.2 ∈ states f ∧ Y z) := by
  rw [machine]
  exact (AlternatingTree.compile_spec (slots k f) (row q l) (row_mono q l) Y).trans
    (by simp only [mem_slots])

variable {b : Bool} {V : Tree n k p} {f : Form n p}
theorem part_size {g f : Form n p} (h : g ∈ parts f) : g.nodeCount ≤ f.nodeCount := by
  induction f with
  | atom a => simp [parts] at h; exact Nat.le_of_eq (congrArg _ h)
  | neg a ih | next _ a ih | always _ a ih =>
    rw [parts] at h
    rcases List.mem_cons.mp h with rfl | m
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (ih m)
  | disj a b ih jh | «until» _ a b ih jh =>
    rw [parts] at h
    rcases List.mem_cons.mp h with rfl | m
    · exact Nat.le_refl _
    · rw [Formula.nodeCount]
      rcases List.mem_append.mp m with l | r
      · have := ih l
        omega
      · have := jh r
        omega

/-- Only smaller obligations or a repetition of the current signed
state can be tested by one transition. -/
theorem trim {l : Letter p} {Y : Slot n k p → Prop} {b : Bool} {f : Form n p}
    (h : delta l (fun d c g => Y (d, c, g)) b f) : row (b, f) l Y := by
  have sub {g : Form n p} {c : Bool} (lt : g.nodeCount < f.nodeCount)
      (hg : delta l (fun d e z => Y (d, e, z)) c g) :
      delta l (fun d e z => Y (d, e, z) ∧ allowed (b, f) (d, e, z)) c g :=
    delta_mono (fun _ _ _ mem yes => ⟨yes, .inl (Nat.lt_of_le_of_lt (part_size mem) lt)⟩) hg
  have loop (A : Fin n → Prop) :
      modal A b (fun d => Y (d,b,f)) →
      modal A b (fun d => Y (d,b,f) ∧ allowed (b,f) (d,b,f)) :=
    modal_mono fun _ y => ⟨y, .inr rfl⟩
  unfold row
  cases f with
  | atom a => cases b <;> exact h
  | neg g => exact sub (c := !b) (g := g) (Nat.lt_succ_self _) h
  | next A g =>
    rw [delta] at h
    exact modal_mono (fun _ y => ⟨y, .inl (Nat.lt_succ_self _)⟩) h
  | always A g =>
    cases b
    · exact And.intro (sub (c := false) (g := g) (Nat.lt_succ_self _) h.1) (loop A h.2)
    · exact Or.imp (sub (c := true) (g := g) (Nat.lt_succ_self _)) (loop A) h
  | disj g t | «until» A g t =>
    have left := fun c => @sub g c (by simp [Formula.nodeCount]; omega)
    have right := fun c => @sub t c (by simp [Formula.nodeCount]; omega)
    first
    | cases b
      · exact Or.imp (left false) (right false) h
      · exact And.imp (left true) (right true) h
    | cases b
      · exact Or.imp (right false) (And.imp (left false) (loop _)) h
      · exact And.imp (right true) (Or.imp (left true) (loop _)) h

/-- Agreement with the unrestricted paper transition on *every* request
set. The graph descent test and finite slot list remove no required pair. -/
theorem transition_iff (b : Bool) (f : Form n p) (q : State n p) (l : Letter p)
    (Y : Slot n k p → Prop) (valid : q ∈ states f) :
    AlternatingTree.Satisfies ((machine k b f).transition q l) Y ↔
      delta l (fun d c g => Y (d,c,g)) q.1 q.2 := by
  rw [transition_spec]
  constructor
  · exact delta_mono fun _ _ _ _ h => h.1.2
  · intro h
    apply trim
    exact delta_mono (fun _ _ _ mem y =>
      ⟨mem_states.mpr (nested (mem_states.mp valid) mem), y⟩) h


/-- Choose a satisfying clause at each node, pruning unused children.
All resulting infinite paths were already present. -/
theorem machine_of_run (h : Accepts V b f) : (machine k b f).Accepts V := by
  obtain ⟨r, hr⟩ := h
  let label := fun x => (r.sign x, r.form x)
  let Y := fun x (z : Slot n k p) => ∃ y, r.edge x y ∧
    r.addr y = z.1 :: r.addr x ∧ label y = z.2
  have sat (x) : AlternatingTree.Satisfies
      ((machine k b f).transition (label x) (V (r.addr x))) (Y x) := by
    apply (transition_spec ..).mpr
    apply delta_mono _ (r.legal x)
    rintro d c g _ ⟨y, edge, a, rfl, rfl⟩
    refine ⟨⟨mem_states.mpr (r.bound _), y, edge, a, rfl⟩, ?_⟩
    rcases r.descent _ _ edge with lt | ⟨eq, sign⟩
    · exact .inl lt
    · exact .inr (Prod.ext sign eq)
  let pick := fun x => (sat x).choose
  have valid (x z) (hz : z ∈ pick x) : Y x z := (sat x).choose_spec.2 z hz
  let t : AlternatingTree.Run (machine k b f) V := {
    Node := r.Node
    root := r.start
    addr := r.addr
    label := label
    initial := ⟨r.initial.1, Prod.ext r.initial.2.1 r.initial.2.2⟩
    valid := fun x => mem_states.mpr (r.bound x)
    pick := pick
    legal := fun x => (sat x).choose_spec.1
    child := fun x z hz => (valid x z hz).choose
    follows := fun x z hz => (valid x z hz).choose_spec.2 }
  refine ⟨t, fun u initial edges => hr u initial ?_⟩
  intro i
  obtain ⟨z, hz, eq⟩ := edges i
  rw [← eq]
  exact (valid _ z hz).choose_spec.1

/-- Drop surplus instructions outside the transition's syntactic support.
The acceptance argument again uses only paths of the original run. -/
theorem run_of_machine (h : (machine k b f).Accepts V) : Accepts V b f := by
  obtain ⟨r, hr⟩ := h
  let edge := fun x y => r.edge x y ∧
    ((r.label y).2.nodeCount < (r.label x).2.nodeCount ∨ r.label y = r.label x)
  let t : Run V b f := {
    Node := r.Node
    start := r.root
    addr := r.addr
    sign := fun x => (r.label x).1
    form := fun x => (r.label x).2
    edge := edge
    initial := ⟨r.initial.1, congrArg Prod.fst r.initial.2, congrArg Prod.snd r.initial.2⟩
    bound := fun x => mem_states.mp (r.valid x)
    descent := fun _ _ e => e.2.imp_right fun eq => ⟨congrArg Prod.snd eq, congrArg Prod.fst eq⟩
    legal := by
      intro x
      have ok := (AlternatingTree.mem_compile.mp (r.legal x)).2
      apply delta_mono _ ok
      rintro d c g _ ⟨mem, allowed'⟩
      let z : Slot n k p := (d, c, g)
      obtain ⟨addr, label⟩ := r.follows x z mem
      refine ⟨r.child x z mem, ⟨⟨z, mem, rfl⟩, ?_⟩, addr, congrArg Prod.fst label,
        congrArg Prod.snd label⟩
      rw [label]
      exact allowed' }
  exact ⟨t, fun u start edges => hr u start (fun i => (edges i).1)⟩

/-- Theorem 50, with signed subformulas and inlined continuations. -/
theorem language (hk : 0 < k) (V : Tree n k p) (f : Form n p) :
    (machine k false f).Accepts V ↔ (FinalTree.regularTree hk V).Satisfies f [] :=
  Iff.trans ⟨run_of_machine, machine_of_run⟩ (root_language hk V f)

/-- Theorem 51 at the library's sufficient branching degree. -/
theorem satisfiable (players : 0 < n) (f : Form n p) :
    Model.Moore.ConcurrentSat players f ↔
      ∃ V, (machine (FinalTree.uniformMoves n f.nodeCount) false f).Accepts V := by
  rw [← nonempty_iff players f]
  exact exists_congr fun _ => ⟨machine_of_run, run_of_machine⟩

end ATL.TreeAutomaton
