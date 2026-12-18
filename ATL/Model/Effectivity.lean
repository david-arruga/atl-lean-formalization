import ATL.Game.Coalition

/-! Local powers of coalitions, GJT13 Definitions 3, 8 and 9.
Predicates range over the entire outcome type, including unattained outcomes. -/
namespace ATL

abbrev Effectivity (Agent S : Type) := (Agent → Prop) → (S → Prop) → Prop

namespace Effectivity
variable {Agent S : Type} (E : Effectivity Agent S)

structure Playable : Prop where
  mono : ∀ {A X Y}, (∀ t, X t → Y t) → E A X → E A Y
  maximal : ∀ X, (¬ E (fun _ => False) (fun t => ¬ X t)) → E (fun _ => True) X
  live : ∀ A, ¬ E A (fun _ => False)
  safe : ∀ A, E A (fun _ => True)
  combine : ∀ {A B X Y}, (∀ a, A a → B a → False) → E A X → E B Y →
    E (fun a => A a ∨ B a) (fun t => X t ∧ Y t)

def Minimal (K : S → Prop) :=
  E (fun _ => False) K ∧ ∀ Y, E (fun _ => False) Y → (∀ t, Y t → K t) → ∀ t, K t → Y t

def TrulyPlayable :=
  E.Playable ∧ ∀ X, E (fun _ => False) X → ∃ K, E.Minimal K ∧ ∀ t, K t → X t

def Generates (K : S → Prop) :=
  ∀ X, E (fun _ => False) X ↔ ∀ t, K t → X t

def Crown := ∀ X, E (fun _ => True) X → ∃ t, X t ∧ E (fun _ => True) (fun u => u = t)

variable {E}

theorem Playable.nonempty (h : E.Playable) {A X} (hx : E A X) : ∃ t, X t := by
  apply Classical.byContradiction
  exact fun no => h.live A (h.mono (fun t ht => no ⟨t, ht⟩) hx)

theorem Playable.grand (h : E.Playable) (X : S → Prop) :
    E (fun _ => True) X ↔ ¬ E (fun _ => False) (fun t => ¬ X t) := by
  refine ⟨fun hx hn => ?_, h.maximal X⟩
  obtain ⟨_, yes, no⟩ := h.nonempty (h.combine (fun _ _ hf => hf) hx hn)
  exact no yes

theorem Playable.restrict (h : E.Playable) {A K X}
    (hk : E (fun _ => False) K) (hx : E A X) : E A (fun t => K t ∧ X t) := by
  simpa only [false_or] using h.combine (fun _ hf _ => hf) hk hx

theorem Playable.coalition (h : E.Playable) {A B X}
    (sub : ∀ a, A a → B a) (hx : E A X) : E B X := by
  have eq : (fun a => A a ∨ (B a ∧ ¬ A a)) = B := by
    funext a
    apply propext
    exact ⟨fun ha => ha.elim (sub a) And.left, fun hb =>
      (Classical.em (A a)).imp_right fun hn => ⟨hb, hn⟩⟩
  rw [← eq]
  exact h.mono (fun _ t => t.1) (h.combine (fun _ ha hb => hb.2 ha) hx
    (h.safe (fun a => B a ∧ ¬ A a)))

theorem Minimal.generates {K} (m : E.Minimal K) (h : E.Playable) : E.Generates K := by
  intro X
  exact ⟨fun hx t ht => (m.2 _ (h.restrict m.1 hx) (fun _ u => u.1) t ht).2,
    fun sub => h.mono sub m.1⟩

theorem Generates.truly {K} (g : E.Generates K) (h : E.Playable) : E.TrulyPlayable :=
  ⟨h, fun X hx => ⟨K, ⟨(g K).mpr (fun _ x => x), fun Y hy _ => (g Y).mp hy⟩,
    (g X).mp hx⟩⟩

theorem truly_iff_generator (h : E.Playable) :
    E.TrulyPlayable ↔ ∃ K, E.Generates K := by
  constructor
  · intro ht
    obtain ⟨K, m, _⟩ := ht.2 _ (h.safe _)
    exact ⟨K, m.generates h⟩
  · rintro ⟨_, g⟩
    exact g.truly h

theorem Generates.grand {K} (g : E.Generates K) (h : E.Playable) (X : S → Prop) :
    E (fun _ => True) X ↔ ∃ t, K t ∧ X t := by
  rw [h.grand, g]
  classical
  simp

theorem truly_iff_crown (h : E.Playable) : E.TrulyPlayable ↔ E.Crown := by
  constructor
  · intro ht X hx
    obtain ⟨K, g⟩ := (truly_iff_generator h).mp ht
    obtain ⟨t, hk, yes⟩ := (g.grand h X).mp hx
    exact ⟨t, yes, (g.grand h _).mpr ⟨t, hk, rfl⟩⟩
  · intro crown
    let K := fun t => E (fun _ => True) (fun u => u = t)
    have hk : E (fun _ => False) K := by
      apply Classical.byContradiction
      intro no
      have outside := h.maximal (fun t => ¬ K t) (fun hn =>
        no (h.mono (fun _ nn => Classical.byContradiction nn) hn))
      obtain ⟨_, miss, hit⟩ := crown _ outside
      exact miss hit
    apply (truly_iff_generator h).mpr
    refine ⟨K, fun X => ⟨?_, fun sub => h.mono sub hk⟩⟩
    intro hx t ht
    obtain ⟨u, hu, eq⟩ := h.nonempty (h.restrict hx ht)
    exact eq ▸ hu

/-- On a finite outcome carrier, remove one avoidable point at a time. -/
theorem Playable.finite (h : E.Playable) (xs : List S) (cover : ∀ t, t ∈ xs) :
    E.TrulyPlayable := by
  let K := fun t => ∀ X, E (fun _ => False) X → X t
  have aux (ys : List S) : E (fun _ => False) (fun t => t ∈ ys → K t) := by
    induction ys with
    | nil => exact h.mono (fun _ _ mem => nomatch mem) (h.safe _)
    | cons t ys ih =>
      by_cases ht : K t
      · exact h.mono (fun u hu mem => (List.mem_cons.mp mem).elim
          (fun eq => eq.symm ▸ ht) hu) ih
      · obtain ⟨X, bad⟩ := Classical.not_forall.mp ht
        have hx : E (fun _ => False) X := Classical.byContradiction fun no =>
          bad (fun yes => (no yes).elim)
        apply h.mono _ (h.restrict hx ih)
        intro u hu mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact (bad (fun _ => hu.1)).elim
        · exact hu.2 rest
  have hk : E (fun _ => False) K := h.mono (fun t ht => ht (cover t)) (aux xs)
  exact (truly_iff_generator h).mpr ⟨K, fun X => ⟨fun hx t ht => ht X hx, fun sub => h.mono sub hk⟩⟩

end Effectivity

namespace Game
variable {Agent S : Type} (G : Game Agent S) (s : S)

def powers : Effectivity Agent S := fun A X => G.cpre A X s

def attained (t : S) := ∃ j, G.next s j = t

theorem playable : (G.powers s).Playable where
  mono sub hx := G.cpre_mono _ sub hx
  maximal X := (G.cpre_all_iff_not_empty_compl X s).mpr
  live A := G.not_cpre_false A s
  safe A := G.cpre_true A s
  combine disjoint hx hy := G.cpre_superadditive disjoint hx hy

theorem attained_generates : (G.powers s).Generates (G.attained s) := by
  intro X
  change G.cpre _ X s ↔ _
  rw [G.cpre_empty_iff]
  constructor
  · rintro h _ ⟨j, rfl⟩
    exact h j
  · exact fun h j => h _ ⟨j, rfl⟩

theorem attained_nonempty : ∃ t, G.attained s t :=
  (G.playable s).nonempty ((G.attained_generates s _).mpr (fun _ x => x))

theorem trulyPlayable : (G.powers s).TrulyPlayable :=
  (G.attained_generates s).truly (G.playable s)

end Game
end ATL
