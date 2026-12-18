import ATL.Model.Effectivity
import ATL.Completeness.MoveTable

/-! Exact local representation (GJT13 Theorem 1) for a positive finite
player signature. A ballot can name a proposed coalition and target.
Only unanimous, entitled nonempty coalitions constrain the result.
The vote and preferred outcome never affect which proposals qualify. -/
namespace ATL.Effectivity
namespace Representation
variable {n : Nat} {S : Type} (E : Effectivity (Fin n) S)

abbrev Proposal (n : Nat) (S : Type) := Option ((Fin n → Prop) × (S → Prop))
abbrev Ballot (n : Nat) (S : Type) := Proposal n S × Fin n × S

def accepted (b : Fin n → Proposal n S) (A : Fin n → Prop) (X : S → Prop) :=
  E A X ∧ (∃ i, A i) ∧ ∀ i, A i → b i = some (A, X)

variable {E} {b : Fin n → Proposal n S}

theorem overlap {A B X Y} (h : accepted E b A X) (k : accepted E b B Y)
    {i} (a : A i) (d : B i) : X = Y :=
  congrArg Prod.snd (Option.some.inj ((h.2.2 i a).symm.trans (k.2.2 i d)))

/-- Process the listed players. After honoring one proposal, the remaining
disjoint proposals can be handled by the remaining members of B. -/
private theorem collect (h : E.Playable) (b : Fin n → Proposal n S) (xs : List (Fin n))
    (B : Fin n → Prop) :
    E B (fun t => ∀ A X, accepted E b A X → (∀ i, A i → B i) →
      (∃ i ∈ xs, A i) → X t) := by
  classical
  induction xs generalizing B with
  | nil =>
    apply h.mono _ (h.safe B)
    rintro _ _ _ _ _ _ ⟨_, bad, _⟩
    cases bad
  | cons i xs ih =>
    by_cases active : ∃ C Y, accepted E b C Y ∧ (∀ j, C j → B j) ∧ C i
    · obtain ⟨C, Y, claim, sub, ci⟩ := active
      let D := fun j => B j ∧ ¬ C j
      have together := h.combine (B := D) (fun _ hc hd => hd.2 hc) claim.1 (ih D)
      apply h.mono _ (h.coalition (fun j hj => hj.elim (sub j) And.left) together)
      intro t ht A X ha inside someA
      by_cases common : ∃ j, A j ∧ C j
      · obtain ⟨_, aj, cj⟩ := common
        rw [overlap ha claim aj cj]
        exact ht.1
      · apply ht.2 A X ha (fun j aj => ⟨inside j aj, fun cj => common ⟨j, aj, cj⟩⟩)
        obtain ⟨j, mem, aj⟩ := someA
        exact ⟨j, (List.mem_cons.mp mem).resolve_left (fun eq => common ⟨j, aj, eq.symm ▸ ci⟩), aj⟩
    · apply h.mono _ (ih B)
      rintro t ht A X ha inside ⟨j, mem, aj⟩
      exact ht A X ha inside ⟨j, (List.mem_cons.mp mem).resolve_left
        (fun eq => active ⟨A, X, ha, inside, eq ▸ aj⟩), aj⟩

variable (E)

def allowed (K : S → Prop) (b : Fin n → Proposal n S) (t : S) :=
  K t ∧ ∀ A X, accepted E b A X → X t

variable {E} {K : S → Prop}

theorem allowed_power (h : E.Playable) (g : E.Generates K) (B : Fin n → Prop)
    (internal : ∀ A X, accepted E b A X → ∀ i, A i → B i) : E B (allowed E K b) := by
  apply h.mono _ (h.restrict ((g K).mpr (fun _ x => x)) (collect h b (List.finRange n) B))
  refine fun t ht => ⟨ht.1, fun A X ha => ht.2 A X ha (internal A X ha) ?_⟩
  obtain ⟨i, hi⟩ := ha.2.1
  exact ⟨i, List.mem_finRange i, hi⟩

def winner (pos : 0 < n) (j : Fin n → Ballot n S) : Fin n :=
  ⟨MoveTable.vote 0 n (fun i => (j i).2.1) % n, Nat.mod_lt _ pos⟩

noncomputable def result (pos : 0 < n) (h : E.Playable) (g : E.Generates K)
    (j : Fin n → Ballot n S) : S := by
  classical
  let b := fun i => (j i).1
  let t := (j (winner pos j)).2.2
  exact if allowed E K b t then t else Classical.choose (h.nonempty
    (allowed_power (b := b) h g (fun _ => True) (fun _ _ _ _ _ => trivial)))

theorem result_allowed (pos : 0 < n) (h : E.Playable) (g : E.Generates K)
    (j : Fin n → Ballot n S) :
    allowed E K (fun i => (j i).1) (result pos h g j) := by
  unfold result
  dsimp only
  split
  · assumption
  · exact Classical.choose_spec _

noncomputable def game (pos : 0 < n) (h : E.Playable) (g : E.Generates K) : Game (Fin n) S where
  Action _ _ := Ballot n S
  actionNonempty s _ := ⟨none, ⟨0, pos⟩, s⟩
  next _ := result pos h g

theorem realizes (pos : 0 < n) (h : E.Playable) (g : E.Generates K)
    (s : S) (A : Fin n → Prop) (X : S → Prop) (hx : E A X) :
    (game pos h g).cpre A X s := by
  refine ⟨fun _ _ => (some (A, X), ⟨0, pos⟩, s), fun j agree => ?_⟩
  have ok := result_allowed pos h g j
  by_cases ha : ∃ i, A i
  · exact ok.2 A X ⟨hx, ha, fun i hi => congrArg Prod.fst (agree i hi)⟩
  · exact (g X).mp (h.coalition (fun i hi => ha ⟨i, hi⟩) hx) _ ok.1

theorem reflects (pos : 0 < n) (h : E.Playable) (g : E.Generates K)
    (s : S) (A : Fin n → Prop) (X : S → Prop) (win : (game pos h g).cpre A X s) :
    E A X := by
  classical
  by_cases outside : ∃ i, ¬ A i
  · obtain ⟨i, hi⟩ := outside
    obtain ⟨m, force⟩ := win
    let b : Fin n → Proposal n S := fun a => if ha : A a then (m a ha).1 else none
    have internal : ∀ C Y, accepted E b C Y → ∀ a, C a → A a := by
      intro C Y claim a ca
      apply Classical.byContradiction
      intro absent
      have eq := claim.2.2 a ca
      simp [b, absent] at eq
    apply h.mono _ (allowed_power h g A internal)
    intro t ht
    obtain ⟨votes, agrees, _, picks⟩ := MoveTable.reply (n := n) (m := 0) (k := n) (l := n)
      (by omega) A ⟨i, hi⟩ i (fun a ha => (m a ha).2.1)
    let j : Fin n → Ballot n S := fun a =>
      (b a, votes a, if ha : A a then (m a ha).2.2 else t)
    have compat : (game pos h g).Compatible A s m j := by
      intro a ha
      change j a = m a ha
      simp only [j, b, dif_pos ha, agrees a ha]
      rfl
    have elected : winner pos j = i := Fin.ext picks
    have pref : (j (winner pos j)).2.2 = t := by rw [elected]; exact dif_neg hi
    have output : result pos h g j = t := by
      unfold result
      dsimp only
      rw [pref, if_pos ht]
    exact output ▸ (show X (result pos h g j) from force j compat)
  · have eq : A = fun _ => True := by
      funext a
      exact propext ⟨fun _ => trivial, fun _ => Classical.byContradiction fun no => outside ⟨a, no⟩⟩
    subst A
    obtain ⟨j, hx⟩ := ((game pos h g).cpre_all_iff X s).mp win
    exact (g.grand h X).mpr ⟨_, (result_allowed pos h g j).1, hx⟩

end Representation

/-- A state of a game gives a strategic game form by retaining just the
local menus and the outcome function. The witness constructed below uses
the same menus and outcome function at every state. -/
def Representable {Agent S : Type} (E : Effectivity Agent S) :=
  ∃ (G : Game Agent S) (s : S), G.powers s = E

theorem representable_iff {n : Nat} {S : Type} (pos : 0 < n) (E : Effectivity (Fin n) S) :
    E.Representable ↔ E.TrulyPlayable := by
  constructor
  · rintro ⟨G, s, rfl⟩
    exact G.trulyPlayable s
  · intro ht
    obtain ⟨K, g⟩ := (truly_iff_generator ht.1).mp ht
    obtain ⟨s, _⟩ := ht.1.nonempty (ht.1.safe (fun _ => False))
    refine ⟨Representation.game pos ht.1 g, s, ?_⟩
    funext A X
    exact propext ⟨Representation.reflects pos ht.1 g s A X,
      Representation.realizes pos ht.1 g s A X⟩

theorem finite_representable_iff {n : Nat} {S : Type} (pos : 0 < n)
    (xs : List S) (cover : ∀ t, t ∈ xs) (E : Effectivity (Fin n) S) :
    E.Representable ↔ E.Playable := by
  rw [representable_iff pos]
  exact ⟨And.left, fun h => h.finite xs cover⟩

end ATL.Effectivity
