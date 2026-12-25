import ATL.Satisfiability.TreeProgress
import ATL.Model.MooreSatisfiability

/-! GvD06, Theorems 50 and 51. The language statement is uniform
in every positive move count. Nonemptiness uses the particular
sufficient degree of FinalTree.bounded_branching_model. -/
namespace ATL.TreeAutomaton
variable {n k p : Nat} {hk : 0 < k} {V : Tree n k p} {b : Bool} {f : Form n p}

theorem nested {g z : Form n p} (h : g ∈ parts f) (i : z ∈ parts g) :
    z ∈ parts f := by
  induction f with
  | atom a =>
    simp [parts] at h
    exact h ▸ i
  | neg a ih | next _ a ih | always _ a ih =>
    rw [parts] at h ⊢
    rcases List.mem_cons.mp h with rfl | m
    · simpa only [parts] using i
    · exact .tail _ (ih m)
  | disj a b ih jh | «until» _ a b ih jh =>
    rw [parts] at h ⊢
    rcases List.mem_cons.mp h with rfl | m
    · simpa only [parts] using i
    · exact .tail _ (List.mem_append.mpr ((List.mem_append.mp m).imp ih jh))

/-- Keep each true signed obligation at each address as one graph node.
The labelled tree of copies is obtained by unfolding from the start. -/
theorem accepts_of_holds (h : holds hk V [] b f) : Accepts V b f := by
  let N := {z : Addr n k × Bool × Form n p // z.2.2 ∈ parts f ∧ holds hk V z.1 z.2.1 z.2.2}
  let addr := fun x : N => x.val.1
  let sign := fun x : N => x.val.2.1
  let form := fun x : N => x.val.2.2
  let edge := fun x y : N => ∃ d, addr y = d :: addr x ∧
    good hk V (addr x) (sign x) (form x) d (sign y) (form y)
  let r : Run V b f := {
    Node := N
    start := ⟨([], b, f), self_mem f, h⟩
    addr := addr
    sign := sign
    form := form
    edge := edge
    initial := ⟨rfl, rfl, rfl⟩
    bound := fun x => x.property.1
    descent := by
      rintro x y ⟨_, _, _, lt | ⟨e, d, _⟩⟩
      · exact .inl lt
      · exact .inr ⟨e, d⟩
    legal := by
      intro x
      apply delta_mono _ (progress x.property.2)
      intro d c g sub ok
      exact ⟨⟨(d :: addr x, c, g), nested x.property.1 sub, ok.1⟩,
        ⟨d, rfl, ok⟩, rfl, rfl, rfl⟩ }
  refine ⟨r, ?_⟩
  intro u _ edges i
  obtain ⟨j, stable⟩ := r.stable u edges
  let cost := fun m => rank hk V (r.addr (u m)) (r.sign (u m)) (r.form (u m))
  obtain ⟨z, ⟨m, hm, eq⟩, min⟩ := least
    (P := fun z => ∃ m, max i j ≤ m ∧ cost m = z) ⟨_, max i j, Nat.le_refl _, rfl⟩
  refine ⟨m, by omega, ?_⟩
  have same : r.form (u (m+1)) = r.form (u m) :=
    (stable _ (by omega)).1.trans (stable _ (by omega)).1.symm
  obtain ⟨d, a, _, down | ⟨_, _, inv | decrease⟩⟩ := edges m
  · change form (u (m+1)) = form (u m) at same
    rw [same] at down
    exact (Nat.lt_irrefl _ down).elim
  · exact inv
  · have lower : z ≤ cost (m+1) := min _ ⟨m+1, by omega, rfl⟩
    have lt : cost (m+1) < cost m := by
      change rank hk V (addr (u (m+1))) _ _ < _
      rwa [a]
    omega

/-- Exact language equality on every input tree, at either polarity. -/
theorem accepts_iff (hk : 0 < k) (V : Tree n k p) (b : Bool) (f : Form n p) :
    Accepts V b f ↔ holds hk V [] b f := by
  refine ⟨fun run => Classical.byContradiction fun bad => ?_, accepts_of_holds⟩
  apply disjoint run
  apply accepts_of_holds (hk := hk)
  cases b
  · exact bad
  · exact Classical.byContradiction bad

theorem root_language (hk : 0 < k) (V : Tree n k p) (f : Form n p) :
    Accepts V false f ↔ (FinalTree.regularTree hk V).Satisfies f [] :=
  accepts_iff hk V false f

open Model.Moore FinalTree

/-- The nonemptiness reduction retains the supplied nonempty signature.
This does not decide automaton nonemptiness. -/
theorem nonempty_iff (players : 0 < n) (f : Form n p) :
    (∃ V : Tree n (uniformMoves n f.nodeCount) p, Accepts V false f) ↔
      ConcurrentSat players f := by
  constructor
  · rintro ⟨V, run⟩
    exact concurrent_of_moore (moore_of_satisfies players
      (regularTree (uniformMoves_pos n f.nodeCount) V)
      ((root_language (uniformMoves_pos n f.nodeCount) V f).mp run))
  · rintro ⟨_, F, V, s, h⟩
    obtain ⟨W, root⟩ := bounded_branching_model (F.model V) h
    exact ⟨W, (root_language (uniformMoves_pos n f.nodeCount) W f).mpr root⟩

end ATL.TreeAutomaton
