import ATL.Model.PositiveNext
import ATL.Model.IndexedATS

/-! The positive simulation test of AHKV98, §5, in the classical state
language. Strategic operators occur positively. Negative literals are allowed.
The converse uses finite lists of possible successors, not finite move sets. -/
namespace ATL.Model
variable {Agent Atom S T : Type}
variable (M : Model Agent S Atom) (N : Model Agent T Atom)
variable (F : (Agent → Prop) → Prop)

structure SimulationFor (R : S → T → Prop) : Prop where
  atoms : ∀ ⦃s t⦄, R s t → ∀ p, M.label s p ↔ N.label t p
  forth : ∀ C, F C → M.MatchesFor N.toGame R C

def PositiveTheory (s : S) (t : T) : Prop :=
  ∀ f, Formula.SupportedBy F (fun _ => False) f → M.Satisfies f s → N.Satisfies f t

theorem SimulationFor.preserves {R : S → T → Prop} (sim : M.SimulationFor N F R)
    {s t} (h : R s t) : M.PositiveTheory N F s t :=
  fun _ ok => ok.transfer sim.atoms sim.forth (fun _ no => no.elim) h

section
variable (B : (Agent → Prop) → Prop)

/-- Inclusion on positive normal forms with independent strategic families. -/
def NextInclusion (s : S) (t : T) : Prop :=
  ∀ f, Formula.PositiveNext F B f → M.Satisfies f s → N.Satisfies f t

/-- Recognize the supported theory of s on a finite test set by conjoining
one separating formula per failed inclusion. No negation of a strategic
formula is introduced. -/
private theorem inclusion_class (p : Atom) (s : S) (ys : List T) :
    ∃ f, Formula.PositiveNext F B f ∧ M.Satisfies f s ∧
      ∀ t ∈ ys, N.Satisfies f t → M.NextInclusion N F B s t := by
  classical
  induction ys with
  | nil =>
    exact ⟨.truth p, .either (.pos p) (.neg p), M.satisfies_truth p s, by simp⟩
  | cons t ys ih =>
    obtain ⟨f, hf, yes, covers⟩ := ih
    by_cases included : M.NextInclusion N F B s t
    · exact ⟨f, hf, yes, fun v mem hv => (List.mem_cons.mp mem).elim
        (fun e => e ▸ included) (fun h => covers v h hv)⟩
    · unfold NextInclusion at included
      obtain ⟨g, ng⟩ := Classical.not_forall.mp included
      have hg := Classical.byContradiction fun no => ng (fun ok => (no ok).elim)
      have good := Classical.byContradiction fun no => ng (fun _ hit => (no hit).elim)
      refine ⟨f.conj g, .both hf hg, (M.satisfies_conj ..).mpr ⟨yes, good⟩, ?_⟩
      intro v mem hv
      obtain ⟨left, right⟩ := (N.satisfies_conj ..).mp hv
      rcases List.mem_cons.mp mem with rfl | tail
      · exact (ng (fun _ _ => right)).elim
      · exact covers v tail left

private theorem inclusion_region (p : Atom) (xs : List S) (ys : List T) :
    ∃ f, Formula.PositiveNext F B f ∧ (∀ s ∈ xs, M.Satisfies f s) ∧
      ∀ t ∈ ys, N.Satisfies f t → ∃ s ∈ xs, M.NextInclusion N F B s t := by
  induction xs with
  | nil =>
    exact ⟨_, .both (.pos p) (.neg p), by simp, fun t _ h => by
      obtain ⟨a,b⟩ := (N.satisfies_conj ..).mp h
      exact (b a).elim⟩
  | cons s xs ih =>
    obtain ⟨f, hf, first, covers⟩ := inclusion_class M N F B p s ys
    obtain ⟨g, hg, rest, others⟩ := ih
    refine ⟨f.disj g, .either hf hg, ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | tail
      · exact Or.inl first
      · exact Or.inr (rest u tail)
    · intro t ht holds
      rcases holds with yes | yes
      · exact ⟨s, .head _, covers t ht yes⟩
      · obtain ⟨u, hu, inc⟩ := others t ht yes
        exact ⟨u, .tail _ hu, inc⟩

theorem inclusion_forward (left : M.ImageFinite) (right : N.ImageFinite) :
    M.SimulationFor N F (M.NextInclusion N F B) where
  atoms {_ _} h p := by
    refine ⟨h (.atom p) (.pos p), ?_⟩
    intro ht
    exact Classical.byContradiction fun hs => h (.neg (.atom p)) (.neg p) hs ht
  forth C hc := by
    classical
    intro s t h m
    by_cases inhabited : Nonempty Atom
    · obtain ⟨xs, allX⟩ := left s
      obtain ⟨ys, allY⟩ := right t
      let allowed := xs.filter fun u => decide (M.moveOutcome C s m u)
      obtain ⟨f, hf, accepts, reflects⟩ :=
        inclusion_region M N F B (Classical.choice inhabited) allowed ys
      have force : M.Satisfies (.next C f) s := (M.satisfies_next_iff_cpre ..).mpr
        ⟨m, fun j hj => accepts _ (List.mem_filter.mpr ⟨allX j, decide_eq_true ⟨j, hj, rfl⟩⟩)⟩
      obtain ⟨k, wins⟩ := (N.satisfies_next_iff_cpre ..).mp (h (.next C f) (.move hc hf) force)
      refine ⟨k, ?_⟩
      rintro _ ⟨j, hj, rfl⟩
      obtain ⟨u, hu, inc⟩ := reflects _ (allY j) (wins j hj)
      exact ⟨u, of_decide_eq_true (List.mem_filter.mp hu).2, inc⟩
    · have impossible (f : Formula Agent Atom) : False := by
        induction f <;> first | assumption | exact inhabited ⟨‹Atom›⟩
      obtain ⟨u, hu⟩ := M.moveOutcome_nonempty C s m
      exact ⟨fun a _ => Classical.choice (N.actionNonempty t a), fun _ _ =>
        ⟨u, hu, fun f => (impossible f).elim⟩⟩

end

theorem positive_simulation (left : M.ImageFinite) (right : N.ImageFinite) :
    M.SimulationFor N F (M.PositiveTheory N F) := by
  have sim := inclusion_forward M N F (fun _ => False) left right
  have e : M.PositiveTheory N F = M.NextInclusion N F (fun _ => False) := by
    funext s t
    exact propext ⟨fun h f ok => h f (Formula.supported_next ok).2,
      fun h => sim.preserves M N F h⟩
  rw [e]
  exact sim

theorem positive_iff_simulated (left : M.ImageFinite) (right : N.ImageFinite) (s : S) (t : T) :
    M.PositiveTheory N F s t ↔ ∃ R, M.SimulationFor N F R ∧ R s t := by
  refine ⟨fun h => ⟨_, positive_simulation M N F left right, h⟩, ?_⟩
  rintro ⟨_, sim, h⟩
  exact sim.preserves M N F h

end ATL.Model

namespace ATL.IndexedATS
variable {Agent Atom S T : Type}
variable (P : IndexedATS Agent S Atom) (Q : IndexedATS Agent T Atom)
variable (F : (Agent → Prop) → Prop)

/-- Pointwise simulation in terms of actual intersections with complementary
proposals. No global condition on an initial set is implicit. -/
theorem positive_iff (left : P.toModel.ImageFinite) (right : Q.toModel.ImageFinite)
    (s : S) (t : T) :
    P.toModel.PositiveTheory Q.toModel F s t ↔
      ∃ R : S → T → Prop, R s t ∧
        (∀ ⦃u v⦄, R u v → ∀ p, P.label u p ↔ Q.label v p) ∧
        ∀ C, F C → P.Matches Q R C := by
  rw [Model.positive_iff_simulated _ _ _ left right]
  constructor
  · rintro ⟨R, sim, h⟩
    exact ⟨R, h, sim.atoms, fun C hc => (P.matches_iff Q R C).mpr (sim.forth C hc)⟩
  · rintro ⟨R, h, atoms, forth⟩
    exact ⟨R, ⟨atoms, fun C hc => (P.matches_iff Q R C).mp (forth C hc)⟩, h⟩

theorem agree_iff (left : P.toModel.ImageFinite) (right : Q.toModel.ImageFinite)
    (s : S) (t : T) :
    P.toModel.AgreeOn Q.toModel (Formula.SupportedBy F F) s t ↔
      ∃ R : S → T → Prop, R s t ∧
        (∀ ⦃u v⦄, R u v → ∀ p, P.label u p ↔ Q.label v p) ∧
        (∀ C, F C → P.Matches Q R C) ∧
        (∀ C, F C → Q.Matches P (fun v u => R u v) C) := by
  rw [Model.supported_iff_bisimilar _ _ _ left right]
  constructor
  · rintro ⟨R, b, h⟩
    exact ⟨R, h, b.atoms, fun C hc => (P.matches_iff Q R C).mpr (b.forth C hc),
      fun C hc => (Q.matches_iff P _ C).mpr (b.back C hc)⟩
  · rintro ⟨R, h, atoms, forth, back⟩
    exact ⟨R, ⟨atoms, fun C hc => (P.matches_iff Q R C).mp (forth C hc),
      fun C hc => (Q.matches_iff P _ C).mp (back C hc)⟩, h⟩

end ATL.IndexedATS
