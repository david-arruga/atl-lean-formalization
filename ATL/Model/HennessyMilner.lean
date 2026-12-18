import ATL.Model.Bisimulation
import ATL.Game.Coalition

/-! The converse of alternating-bisimulation invariance for image-finite
perfect-information games. Separators use only Boolean operations and
coalitional next. The enumeration is of local successor states, not moves. -/
namespace ATL
variable {Agent Atom S T : Type}

/-- The Boolean fragment with arbitrarily nested strategic next. -/
def Formula.NextOnly : Formula Agent Atom → Prop
  | .atom _ => True
  | .neg f | .next _ f => f.NextOnly
  | .disj f g => f.NextOnly ∧ g.NextOnly
  | .always .. | .until .. => False

/-- All immediate successors of each state are covered by a finite list. -/
def Game.ImageFinite (G : Game Agent S) : Prop :=
  ∀ s, ∃ xs : List S, ∀ j, G.next s j ∈ xs

theorem Game.imageFinite_fin {q : Nat} (G : Game Agent (Fin q)) : G.ImageFinite :=
  fun _ => ⟨List.finRange q, fun _ => List.mem_finRange _⟩

namespace Model
variable (M : Model Agent S Atom) (N : Model Agent T Atom)

def NextEquivalent (s : S) (t : T) : Prop :=
  ∀ f : Formula Agent Atom, f.NextOnly → (M.Satisfies f s ↔ N.Satisfies f t)

def LogicallyEquivalent (s : S) (t : T) : Prop :=
  ∀ f : Formula Agent Atom, M.Satisfies f s ↔ N.Satisfies f t

/-- Formula families closed under the Boolean constructors of ATL. -/
structure BooleanFragment (Agent Atom : Type) where
  mem : Formula Agent Atom → Prop
  atom : ∀ p, mem (.atom p)
  neg : ∀ {f}, mem f → mem (.neg f)
  disj : ∀ {f g}, mem f → mem g → mem (.disj f g)

def AgreeOn (F : Formula Agent Atom → Prop) (s : S) (t : T) :=
  ∀ f, F f → (M.Satisfies f s ↔ N.Satisfies f t)

variable (F : BooleanFragment Agent Atom)

theorem fragment_separator {s t} (h : ¬ (M.AgreeOn N F.mem) s t) :
    ∃ f, F.mem f ∧ M.Satisfies f s ∧ ¬ N.Satisfies f t := by
  classical
  apply Classical.byContradiction
  intro none
  apply h
  intro f hf
  constructor
  · intro hm
    exact Classical.byContradiction fun hn => none ⟨f, hf, hm, hn⟩
  · intro hn
    exact Classical.byContradiction fun hm => none ⟨f.neg, F.neg hf, hm, fun neg => neg hn⟩

/-- On a finite list of target states one conjunction recognizes exactly
those that agree with the source state on every next-fragment formula. -/
private theorem class_formula (p : Atom) (s : S) (ys : List T) :
    ∃ f, F.mem f ∧ M.Satisfies f s ∧
      ∀ t ∈ ys, N.Satisfies f t → (M.AgreeOn N F.mem) s t := by
  classical
  induction ys with
  | nil =>
    refine ⟨.disj (.atom p) (.neg (.atom p)), F.disj (F.atom p) (F.neg (F.atom p)), ?_, by simp⟩
    exact Classical.em _
  | cons t ys ih =>
    obtain ⟨f, hf, holds, covers⟩ := ih
    by_cases eqv : (M.AgreeOn N F.mem) s t
    · exact ⟨f, hf, holds, fun v mem hv => (List.mem_cons.mp mem).elim
        (fun e => e ▸ eqv) (fun h => covers v h hv)⟩
    · obtain ⟨g, hg, yes, no⟩ := fragment_separator M N F eqv
      refine ⟨f.conj g, F.neg (F.disj (F.neg hf) (F.neg hg)), (M.satisfies_conj ..).mpr ⟨holds, yes⟩, ?_⟩
      intro v mem hv
      obtain ⟨left, right⟩ := (N.satisfies_conj ..).mp hv
      rcases List.mem_cons.mp mem with rfl | tail
      · exact (no right).elim
      · exact covers v tail left

private theorem region_formula (p : Atom) (xs : List S) (ys : List T) :
    ∃ f, F.mem f ∧ (∀ s ∈ xs, M.Satisfies f s) ∧
      ∀ t ∈ ys, N.Satisfies f t → ∃ s ∈ xs, (M.AgreeOn N F.mem) s t := by
  induction xs with
  | nil =>
    refine ⟨.neg (.disj (.atom p) (.neg (.atom p))), F.neg (F.disj (F.atom p) (F.neg (F.atom p))), by simp, ?_⟩
    exact fun _ _ h => (h (Classical.em _)).elim
  | cons s xs ih =>
    obtain ⟨f, hf, first, covers⟩ := class_formula M N F p s ys
    obtain ⟨g, hg, rest, others⟩ := ih
    refine ⟨f.disj g, F.disj hf hg, ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | tail
      · exact Or.inl first
      · exact Or.inr (rest u tail)
    · intro t ht holds
      rcases holds with yes | yes
      · exact ⟨s, .head _, covers t ht yes⟩
      · obtain ⟨u, hu, eqv⟩ := others t ht yes
        exact ⟨u, .tail _ hu, eqv⟩

theorem match_for_of_fragment (left : M.ImageFinite) (right : N.ImageFinite) {s t}
    (C : Agent → Prop) (lift : ∀ f, F.mem f → M.Satisfies (.next C f) s → N.Satisfies (.next C f) t)
    (m : M.CoalitionMove C s) : ∃ k : N.CoalitionMove C t,
      ∀ v, N.moveOutcome C t k v → ∃ u, M.moveOutcome C s m u ∧ M.AgreeOn N F.mem u v := by
  classical
  by_cases inhabited : Nonempty Atom
  · obtain ⟨xs, allX⟩ := left s
    obtain ⟨ys, allY⟩ := right t
    let allowed := xs.filter fun u => decide (M.moveOutcome C s m u)
    obtain ⟨f, hf, accepts, reflects⟩ := region_formula M N F (Classical.choice inhabited) allowed ys
    have force : M.Satisfies (.next C f) s := (M.satisfies_next_iff_cpre ..).mpr
      ⟨m, fun j hj => accepts _ (List.mem_filter.mpr ⟨allX j, decide_eq_true ⟨j, hj, rfl⟩⟩)⟩
    obtain ⟨k, wins⟩ := (N.satisfies_next_iff_cpre ..).mp (lift f hf force)
    refine ⟨k, ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨u, hu, matchU⟩ := reflects _ (allY j) (wins j hj)
    exact ⟨u, of_decide_eq_true (List.mem_filter.mp hu).2, matchU⟩
  · have impossible (f : Formula Agent Atom) : False := by
      induction f <;> first | assumption | exact inhabited ⟨‹Atom›⟩
    obtain ⟨u, hu⟩ := M.moveOutcome_nonempty C s m
    exact ⟨fun a _ => Classical.choice (N.actionNonempty t a), fun _ _ =>
      ⟨u, hu, fun f => (impossible f).elim⟩⟩

theorem match_of_fragment (left : M.ImageFinite) (right : N.ImageFinite) {s t}
    (lift : ∀ C f, F.mem f → M.Satisfies (.next C f) s → N.Satisfies (.next C f) t)
    (C : Agent → Prop) (m : M.CoalitionMove C s) : ∃ k : N.CoalitionMove C t,
      ∀ v, N.moveOutcome C t k v → ∃ u, M.moveOutcome C s m u ∧ M.AgreeOn N F.mem u v :=
  match_for_of_fragment M N F left right C (lift C) m

private def nextFragment : BooleanFragment Agent Atom :=
  ⟨Formula.NextOnly, fun _ => trivial, fun h => h, fun h k => ⟨h,k⟩⟩

private theorem match_next (left : M.ImageFinite) (right : N.ImageFinite) :
    M.MatchesMoves N.toGame (M.NextEquivalent N) :=
  fun {_ _} eqv => match_of_fragment M N nextFragment left right (fun C f hf => (eqv (.next C f) hf).mp)

theorem nextEquivalent_bisimulation (left : M.ImageFinite) (right : N.ImageFinite) :
    AlternatingBisimulation M N (M.NextEquivalent N) where
  atoms {_ _} h p := h (.atom p) trivial
  forth := match_next M N left right
  back := by
    intro t s eqv C m
    obtain ⟨k, hits⟩ := match_next N M right left (fun f hf => (eqv f hf).symm) C m
    refine ⟨k, fun u hu => ?_⟩
    obtain ⟨v, hv, rev⟩ := hits u hu
    exact ⟨v, hv, fun f hf => (rev f hf).symm⟩

theorem nextEquivalent_iff_logicallyEquivalent (left : M.ImageFinite) (right : N.ImageFinite)
    (s : S) (t : T) : M.NextEquivalent N s t ↔ M.LogicallyEquivalent N s t :=
  ⟨fun h f => (nextEquivalent_bisimulation M N left right).satisfies_iff f h,
   fun h f _ => h f⟩

/-- The relation of full ATL equivalence is itself a bisimulation. -/
theorem logicallyEquivalent_bisimulation (left : M.ImageFinite) (right : N.ImageFinite) :
    AlternatingBisimulation M N (M.LogicallyEquivalent N) := by
  have eq : M.NextEquivalent N = M.LogicallyEquivalent N :=
    funext fun s => funext fun t => propext (M.nextEquivalent_iff_logicallyEquivalent N left right s t)
  exact eq ▸ M.nextEquivalent_bisimulation N left right

/-- Hennessy–Milner characterization for classical ATL at a pair of states. -/
theorem logicallyEquivalent_iff_bisimilar (left : M.ImageFinite) (right : N.ImageFinite)
    (s : S) (t : T) : M.LogicallyEquivalent N s t ↔
      ∃ R, AlternatingBisimulation M N R ∧ R s t :=
  ⟨fun h => ⟨_, logicallyEquivalent_bisimulation M N left right, h⟩,
   fun ⟨_, b, hr⟩ f => b.satisfies_iff f hr⟩

/-- A next-fragment formula separates any non-bisimilar pair in the
specified orientation. This is classical existence of a finite formula. -/
theorem exists_next_separator_of_not_bisimilar (left : M.ImageFinite) (right : N.ImageFinite)
    {s : S} {t : T} (h : ¬ ∃ R, AlternatingBisimulation M N R ∧ R s t) :
    ∃ f, f.NextOnly ∧ M.Satisfies f s ∧ ¬ N.Satisfies f t :=
  fragment_separator M N nextFragment (fun eqv => h ⟨_, nextEquivalent_bisimulation M N left right, eqv⟩)

end Model
end ATL
