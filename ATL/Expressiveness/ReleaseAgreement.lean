import ATL.Expressiveness.ReleaseFamily

namespace ATL.Game

variable {Agent State : Type} (G : Game Agent State)

/-- At the current state the greatest fixed point admits a self-loop. -/
theorem safe_local (C : Agent → Prop) (P : State → Prop) (s : State) :
    G.safe C P s ↔ P s ∧ G.cpre C (fun u => u = s ∨ G.safe C P u) s := by
  have enlarge {v} (h : G.safe C P v) := G.cpre_mono C
    (fun u (hu : G.safe C P u) => Or.inr (a := u = s) hu) (G.safe_postfixed h).2
  constructor
  · intro h
    exact ⟨(G.safe_postfixed h).1, enlarge h⟩
  · intro h
    apply G.safe_of_invariant C P (fun u => u = s ∨ G.safe C P u) _ s (.inl rfl)
    rintro u (rfl | hu)
    · exact h
    · exact ⟨(G.safe_postfixed hu).1, enlarge hu⟩

/-- Until must hit the target or force a first step away from the current state. -/
theorem reachUntil_local (C : Agent → Prop) (P T : State → Prop) (s : State) :
    G.reachUntil C P T s ↔ T s ∨
      (P s ∧ G.cpre C (fun u => u ≠ s ∧ G.reachUntil C P T u) s) := by
  let Y := fun u => u ≠ s ∧ G.reachUntil C P T u
  have liftStep (u) (h : G.untilStep C P T Y u) : G.reachUntil C P T u := by
    apply (G.reachUntil_unfold C P T u).mpr
    exact h.imp_right fun h => ⟨h.1, G.cpre_mono C (fun _ (hu : Y _) => hu.2) h.2⟩
  refine ⟨fun win => ?_, liftStep s⟩
  apply Classical.byContradiction
  intro denied
  have closed (u) (h : G.untilStep C P T Y u) : Y u :=
    ⟨fun eq => by subst u; exact denied h, liftStep u h⟩
  exact (G.reachUntil_induction C P T Y closed win).1 rfl

end ATL.Game

namespace ATL.ReleaseFamily

variable {n : Nat}

/-- The Boolean selects the greatest (G) or least (U) fixed point. -/
private def region (safety : Bool) (C : Bool → Prop) (P T : Loc n → Prop) :=
  if safety then (model n).safe C P else (model n).reachUntil C P T

private def hit (safety : Bool) (T : Loc n → Prop) (s : Loc n) := safety = false ∧ T s

private theorem local_eq (g : Bool) (C : Bool → Prop) (P T : Loc n → Prop) (s : Loc n) :
    region g C P T s ↔ hit g T s ∨ (P s ∧ (model n).cpre C
      (fun u => if u = s then g = true else region g C P T u) s) := by
  have least (u : Loc n) (Q : Prop) : (if u = s then False else Q) ↔ u ≠ s ∧ Q := by
    split <;> simp_all
  have greatest (u : Loc n) (Q : Prop) : (if u = s then True else Q) ↔ u = s ∨ Q := by
    split <;> simp_all
  cases g
  · simpa [region, hit, least] using (model n).reachUntil_local C P T s
  · simpa [region, hit, greatest] using (model n).safe_local C P s

private theorem lower_ne_b (i : Fin n) : lower i ≠ .b i := by unfold lower; split <;> simp

private theorem region_a (g : Bool) (C : Bool → Prop) (P T : Loc n → Prop) (i : Fin n) :
    region g C P T (.a i) ↔ hit g T (.a i) ∨ (P (.a i) ∧ g = true) := by
  rw [local_eq, a_pre]; simp

private theorem region_b (g : Bool) (C : Bool → Prop) (P T : Loc n → Prop) (i : Fin n) :
    region g C P T (.b i) ↔ hit g T (.b i) ∨ (P (.b i) ∧ region g C P T (lower i)) := by
  rw [local_eq, b_pre]; simp [lower_ne_b]

/-- At either root, all temporal dependence on lower levels passes through L. -/
private def transfer (g : Bool) (t : Team) (P T : Loc n → Prop) (p : Bool) (i : Fin n)
    (L : Prop) := hit g T (.root p i) ∨ (P (.root p i) ∧ t.pre false L
      (hit g T (.a i) ∨ (P (.a i) ∧ g = true)) (hit g T (.b i) ∨ (P (.b i) ∧ L)) (g = true))

private theorem region_root (g : Bool) (t : Team) (P T : Loc n → Prop) (p : Bool) (i : Fin n) :
    region g t.members P T (.root p i) ↔ transfer g t P T p i (region g t.members P T (lower i)) := by
  rw [local_eq, root_pre]
  simp only [lower_ne_root, if_false, reduceCtorEq, if_true, region_a, region_b]
  cases t <;> cases g <;> simp [transfer, hit, Team.pre] <;> grind

private inductive Kind where | root (p : Bool) | a | b

private def atLevel (i : Fin n) : Kind → Loc n
  | .root p => .root p i
  | .a => .a i
  | .b => .b i

private def matching : Kind → Kind → Prop
  | .root _, .root _ | .a, .a | .b, .b => True
  | _, _ => False

/-- Above a cutoff all roots agree, all a-states agree, and all b-states agree. -/
private def Flat (k : Nat) (P : Loc n → Prop) := ∀ (i j : Fin n), k ≤ i.val → k ≤ j.val →
  ∀ x y, matching x y → (P (atLevel i x) ↔ P (atLevel j y))

private theorem lower_index {k} (i : Fin n) (h : k + 1 ≤ i.val) :
    ∃ j : Fin n, lower i = .root false j ∧ k ≤ j.val ∧ j.val + 1 = i.val := by
  have pos : i.val ≠ 0 := by omega
  unfold lower
  rw [dif_neg pos]
  exact ⟨_, rfl, by simp; omega, by simp; omega⟩

private theorem next_flat {k} (t : Team) {P : Loc n → Prop} (h : Flat k P) :
    Flat (k+1) ((model n).cpre t.members P) := by
  intro i j hi hj x y m
  obtain ⟨u,eu,hu,_⟩ := lower_index i hi
  obtain ⟨v,ev,hv,_⟩ := lower_index j hj
  have hL : P (lower i) ↔ P (lower j) := eu ▸ ev ▸ h u v hu hv (.root false) (.root false) trivial
  have same := h i j (by omega) (by omega)
  cases x <;> cases y <;> try contradiction
  case root.root p q =>
    change (model n).cpre _ _ (.root p i) ↔ (model n).cpre _ _ (.root q j)
    rw [root_pre, root_pre]
    have hs := same (.root p) (.root q) trivial
    have ha := same .a .a trivial
    have hb := same .b .b trivial
    have hl := h u i hu (by omega) (.root false) (.root p) trivial
    simp only [atLevel] at hs ha hb hl
    cases t <;> simp only [Team.pre] <;> grind
  case a.a => simpa only [atLevel, a_pre] using same .a .a trivial
  case b.b => simpa only [atLevel, b_pre] using hL

private theorem transfer_same {k} (g : Bool) (t : Team) {P T : Loc n → Prop}
    (hp : Flat k P) (ht : Flat k T) (i j : Fin n) (hi : k ≤ i.val) (hj : k ≤ j.val)
    (p q : Bool) (L : Prop) : transfer g t P T p i L ↔ transfer g t P T q j L := by
  have pairs (Q : Loc n → Prop) (h : Flat k Q) :
      (Q (.root p i) ↔ Q (.root q j)) ∧ (Q (.a i) ↔ Q (.a j)) ∧ (Q (.b i) ↔ Q (.b j)) :=
    ⟨h i j hi hj (.root p) (.root q) trivial, h i j hi hj .a .a trivial, h i j hi hj .b .b trivial⟩
  obtain ⟨pr,pa,pb⟩ := pairs P hp
  obtain ⟨tr,ta,tb⟩ := pairs T ht
  simp only [transfer, hit, pr, pa, pb, tr, ta, tb]

private theorem transfer_mono (g : Bool) (t : Team) (P T : Loc n → Prop)
    (p : Bool) (i : Fin n) {L M : Prop} (le : L → M) :
    transfer g t P T p i L → transfer g t P T p i M := by
  cases t <;> simp only [transfer, Team.pre] <;> grind

private theorem prop_idem (F : Prop → Prop) (mono : ∀ {A B}, (A → B) → F A → F B) (X : Prop) :
    F (F X) ↔ F X := by
  classical
  by_cases hx : X <;> by_cases hf : F X
  · exact iff_of_true (mono (fun _ => hf) hf) hf
  · exact iff_of_false (fun h => hf (mono (fun _ => hx) h)) hf
  · exact iff_of_true (mono (fun h => (hx h).elim) hf) hf
  · exact iff_of_false (fun h => hf (mono (fun h => (hf h).elim) h)) hf

private theorem temporal_flat {k} (g : Bool) (t : Team) {P T : Loc n → Prop}
    (hp : Flat k P) (ht : Flat k T) : Flat (k+1) (region g t.members P T) := by
  intro i j hi hj x y m
  let base : Fin n := ⟨k, by have := i.isLt; omega⟩
  let W := region g t.members P T
  let F := transfer g t P T false base
  have step (u : Fin n) (hu : k ≤ u.val) (p : Bool) :
      W (.root p u) ↔ F (W (lower u)) :=
    (region_root ..).trans (transfer_same g t hp ht u base hu (Nat.le_refl k) p false _)
  have stable (v : Nat) (u : Fin n) (hv : u.val = v) (hu : k ≤ v) (p : Bool) :
      W (.root p u) ↔ F (W (lower base)) := by
    induction v using Nat.strongRecOn generalizing u p with
    | ind v ih =>
      rw [step u (by omega)]
      by_cases eq : v = k
      · have : u = base := Fin.ext (hv.trans eq)
        rw [this]
      · obtain ⟨prev, e, bound, size⟩ := lower_index (k := k) u (by omega)
        rw [e, propext (ih prev.val (by omega) prev rfl bound false)]
        exact prop_idem F (fun le => transfer_mono g t P T false base le) _
  have roots (u v : Fin n) (hu : k ≤ u.val) (hv : k ≤ v.val) (p q : Bool) :
      W (.root p u) ↔ W (.root q v) := (stable _ u rfl hu p).trans (stable _ v rfl hv q).symm
  cases x <;> cases y <;> try contradiction
  case root.root p q => exact roots i j (by omega) (by omega) p q
  case a.a =>
    simp only [atLevel, region_a, hit]
    rw [show T (.a i) ↔ T (.a j) from ht i j (by omega) (by omega) .a .a trivial,
        show P (.a i) ↔ P (.a j) from hp i j (by omega) (by omega) .a .a trivial]
  case b.b =>
    obtain ⟨u,eu,hu,_⟩ := lower_index i hi
    obtain ⟨v,ev,hv,_⟩ := lower_index j hj
    simp only [atLevel, region_b, hit, eu, ev]
    rw [show T (.b i) ↔ T (.b j) from ht i j (by omega) (by omega) .b .b trivial,
        show P (.b i) ↔ P (.b j) from hp i j (by omega) (by omega) .b .b trivial,
        show region g t.members P T (.root false u) ↔ region g t.members P T (.root false v) from roots u v hu hv false false]

private theorem size_pos (f : Formula Bool Atom) : 0 < f.nodeCount := by
  cases f <;> simp [Formula.nodeCount]

private theorem formula_flat (f : Formula Bool Atom) :
    ∀ k, f.nodeCount ≤ k+1 → Flat k ((model n).Satisfies f) := by
  induction f with
  | atom letter =>
    intro k _ i j _ _ x y m
    cases x <;> cases y <;> cases letter <;> first | contradiction | rfl
  | neg f ih =>
    intro k bound i j hi hj x y m
    exact not_congr (ih k (by simp only [Formula.nodeCount] at bound; omega) i j hi hj x y m)
  | disj f h ih jh =>
    intro k bound i j hi hj x y m
    simp only [Formula.nodeCount] at bound
    exact or_congr (ih k (by omega) i j hi hj x y m) (jh k (by omega) i j hi hj x y m)
  | next C f ih =>
    rintro (_ | k) bound
    · have := size_pos f; simp only [Formula.nodeCount] at bound; omega
    · obtain ⟨t,rfl⟩ := team_exists C
      simpa only [funext fun s => propext ((model n).satisfies_next_iff_cpre t.members f s)] using
        next_flat t (ih k (by simp only [Formula.nodeCount] at bound; omega))
  | always C f ih =>
    rintro (_ | k) bound
    · have := size_pos f; simp only [Formula.nodeCount] at bound; omega
    · obtain ⟨t,rfl⟩ := team_exists C
      have sub := ih k (by simp only [Formula.nodeCount] at bound; omega)
      exact temporal_flat true t sub sub
  | «until» C f h ih jh =>
    rintro (_ | k) bound
    · have := size_pos f; simp only [Formula.nodeCount] at bound; omega
    · obtain ⟨t,rfl⟩ := team_exists C
      simp only [Formula.nodeCount] at bound
      exact temporal_flat false t (ih k (by omega)) (jh k (by omega))

/-- Roots at paper levels at least the formula's syntax-tree size agree,
including roots of different levels and of either kind in the same prefix. -/
theorem roots_agree (f : Formula Bool Atom) (i j : Fin n) (p q : Bool)
    (hi : f.nodeCount ≤ i.val+1) (hj : f.nodeCount ≤ j.val+1) :
    (model n).Satisfies f (.root p i) ↔ (model n).Satisfies f (.root q j) :=
  formula_flat f (f.nodeCount-1) (by omega) i j (by omega) (by omega) (.root p) (.root q) trivial

/-- The b-states in Lemma 4.4 also agree throughout the same range. -/
theorem b_agree (f : Formula Bool Atom) (i j : Fin n)
    (hi : f.nodeCount ≤ i.val+1) (hj : f.nodeCount ≤ j.val+1) :
    (model n).Satisfies f (.b i) ↔ (model n).Satisfies f (.b j) :=
  formula_flat f (f.nodeCount-1) (by omega) i j (by omega) (by omega) .b .b trivial

/-- No classical ATL formula defines strategic weak until a W b on all
finite prefixes of Figure 6 (LMO, Theorem 4.3). -/
theorem release_not_definable :
    ¬ ∃ f : Formula Bool Atom, ∀ (n : Nat) (s : Loc n), (model n).Satisfies f s ↔ Wins s :=
  no_definition_of_top_agreement fun _ f bound => roots_agree f _ _ false true bound bound

end ATL.ReleaseFamily
