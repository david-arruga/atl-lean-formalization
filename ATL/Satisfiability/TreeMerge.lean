import ATL.Satisfiability.TreePairs

/-! From a Büchi run to a winning region. Choose one reachable occurrence
per active state at the common address. For a debt choose an occurrence
meeting the current bound. Choices can depend on the pair. -/
namespace ATL.AlternatingTree.Run
variable {L Q : Type} {d : Nat} {M : Machine L Q d} {V : List (Fin d) → L}
  (r : Run M V)

def atState (w : List (Fin d)) (q : Q) (x : r.Node) :=
  r.Seen x ∧ r.addr x = w ∧ r.label x = q

def inside (w : List (Fin d)) (p : Pair Q) :=
  M.valid p ∧ ∀ q, p.active q → ∃ x, r.atState w q x

def region (p : Pair Q) := ∃ w, r.inside w p

def within (w : List (Fin d)) (p : Pair Q) (k : Nat) :=
  ∀ q, p.due q → ∃ x, r.atState w q x ∧ r.delay k x

theorem uniform (h : r.Buchi) {w p} (a : r.inside w p) : ∃ k, r.within w p k := by
  let P := fun q k => ∃ x, r.atState w q x ∧ r.delay k x
  have up : ∀ q i j, i ≤ j → P q i → P q j := by
    rintro q i j le ⟨x,b,c⟩
    exact ⟨x,b,r.delay_up le x c⟩
  have each (q) (_ : q ∈ M.states) (b : p.due q) : ∃ k, P q k := by
    obtain ⟨x,u⟩ := a.2 q (a.1.2 q b).1
    obtain ⟨k,g⟩ := r.bounded h u.1
    exact ⟨k,x,u,g⟩
  obtain ⟨k,u⟩ := finite_max M.states p.due P up each
  exact ⟨k,fun q b => u q (a.1.1 q (a.1.2 q b).1) b⟩

theorem representative {w p k} (a : r.inside w p) (b : r.within w p k)
    (q : Q) (u : p.active q) :
    ∃ x, r.atState w q x ∧ (p.due q → r.delay k x) := by
  by_cases z : p.due q
  · obtain ⟨x,t,h⟩ := b q z
    exact ⟨x,t,fun _ => h⟩
  · obtain ⟨x,t⟩ := a.2 q u
    exact ⟨x,t,fun v => (z v).elim⟩

theorem choose {w p k} (a : r.inside w p) (b : r.within w p k) :
    ∃ R, M.legal p (V w) R ∧
      ∀ i, r.inside (i :: w) (M.send p R i) ∧
        (¬ p.clear → r.within (i :: w) (M.send p R i) (k-1)) := by
  let x (q : Q) (u : p.active q) := (r.representative a b q u).choose
  have spec (q : Q) (u : p.active q) :
      r.atState w q (x q u) ∧ (p.due q → r.delay k (x q u)) :=
    (r.representative a b q u).choose_spec
  let R : Family Q d := fun q z => ∃ u, z ∈ r.pick (x q u)
  have legal : M.legal p (V w) R := by
    constructor
    · intro q u
      have m := r.legal (x q u)
      rw [(spec q u).1.2.1,(spec q u).1.2.2] at m
      exact ⟨_,m,fun _ h => ⟨u,h⟩⟩
    · rintro q z ⟨u,m⟩
      exact ⟨u,M.closed _ _ _ (r.legal _) z m⟩
  have child (q t : Q) (u : p.active q) (i : Fin d) (m : (i,t) ∈ r.pick (x q u)) :
      r.atState (i :: w) t (r.child _ _ m) := by
    obtain ⟨s,e,_⟩ := (spec q u).1
    obtain ⟨g,j⟩ := r.follows _ _ m
    exact ⟨.step s ⟨_,m,rfl⟩,by rw [g,e],j⟩
  refine ⟨R,legal,fun i => ⟨⟨M.child_valid legal i,?_⟩,?_⟩⟩
  · rintro t ⟨q,_,u,m⟩
    exact ⟨_,child q t u i m⟩
  · rintro active t ⟨_,q,track,u,m⟩
    have due := track.resolve_right (fun z => active z.1)
    have non : ¬ M.accepting (r.label (x q u)) := by
      rw [(spec q u).1.2.2]
      exact (a.1.2 _ due).2
    refine ⟨_,child q t u i m,?_⟩
    have z := (spec q u).2 due
    cases k with
    | zero => exact (non z).elim
    | succ k =>
      rw [delay] at z
      exact z.resolve_left non _ ⟨_,m,rfl⟩

theorem progress {w p k} (a : r.inside w p) (b : r.within w p k) :
    M.phase r.region k p := by
  induction k generalizing w p with
  | zero =>
    obtain ⟨R,l,g⟩ := r.choose a b
    refine ⟨?_,V w,R,l,fun i => ⟨_,(g i).1⟩⟩
    intro q h
    obtain ⟨x,t,y⟩ := b q h
    have z : M.accepting (r.label x) := y
    rw [t.2.2] at z
    exact (a.1.2 _ h).2 z
  | succ k ih =>
    obtain ⟨R,l,g⟩ := r.choose a b
    refine ⟨V w,R,l,fun i => ⟨⟨_,(g i).1⟩,?_⟩⟩
    by_cases c : p.clear
    · exact Or.inl c
    · exact Or.inr (ih (g i).1 ((g i).2 c))

theorem wins (h : r.Buchi) : M.Wins := by
  refine ⟨r.region,?_,[],M.initial_valid,?_⟩
  · rintro p ⟨w,a⟩
    obtain ⟨k,b⟩ := r.uniform h a
    exact ⟨a.1,k,r.progress a b⟩
  · rintro q (e : q = M.start)
    exact ⟨r.root,.start,r.initial.1,r.initial.2.trans e.symm⟩

end ATL.AlternatingTree.Run
