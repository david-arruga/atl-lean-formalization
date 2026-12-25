import ATL.Satisfiability.HintikkaBoundary
import ATL.Satisfiability.HintikkaBound
import ATL.Satisfiability.HintikkaMarking

/-! SAT-019 and SAT-020. Check both kinds of perpetual postponement and
compare the atomic expansion of a partial label with a full truth label. -/
namespace ATL.Hintikka.Tests
open Minimality Form Tableau

def localRules (D : T → Prop) : Prop :=
  consistent D ∧ Closed D ∧
  (∀ C f, D (next C f) → one.cpre C (fun _ => D f) ()) ∧
  (∀ C f, D (neg (next C f)) →
    ∃ c : one.CompletionMove C (), ∀ m, (fun _ : Unit => D (neg f)) (one.next () (c m).val))

theorem pending_until : localRules node ∧ ¬ Structure one.toGame (fun _ => node) := by
  refine ⟨⟨consistent_node,node_closed,?_,?_⟩,?_⟩
  · intro C f h
    refine ⟨fun _ _ => (0 : Fin 1),fun _ _ => ?_⟩
    simp [node,seed,body,loop,u,delay,x,conj,a] at h ⊢
    grind
  · intro C f h
    simp [node,seed,body,loop,u,delay,x,conj,a] at h
  · intro H
    obtain ⟨F,z⟩ := H.fulfil () all a b (by change node u; simp [node])
    obtain ⟨path,play⟩ := one.outcome_nonempty all () F
    obtain ⟨_,hit,_⟩ := z path play
    exact absent hit

def keep := always empty a
def waiting (f : T) := f = neg keep ∨ f = neg (next empty keep)

theorem pending_failure : localRules waiting ∧ ¬ Structure one.toGame (fun _ => waiting) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · simp [consistent,waiting,keep]
  · have ne : (fun _ : Fin 1 => True) ≠ empty := by
      intro eq
      exact (congrFun eq 0).mp trivial
    constructor <;> simp only [waiting,keep] <;> grind
  · intro C f h
    simp [waiting] at h
  · intro C f h
    simp [waiting,keep] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨fun m => ⟨_,(one.exists_completion empty () m).choose_spec⟩,fun _ => .inl rfl⟩
  · intro H
    obtain ⟨R,k⟩ := H.failure () empty a (.inl rfl)
    have o : one.CompletionOutcome empty () R (fun _ => ()) :=
      ⟨rfl,fun _ => ⟨fun _ _ => (0 : Fin 1),rfl⟩⟩
    obtain ⟨_,hit⟩ := k _ o
    change waiting (neg a) at hit
    simp [waiting,a,keep] at hit

theorem partial_labels :
    Structure one.toGame ((fun _ _ => False) : Labels (Fin 1) Unit Bool) ∧
    ¬ (fun _ : T => False) (neg a) ∧
    (expand one.toGame (fun _ _ => False)).Satisfies (core (neg a)) () := by
  refine ⟨?_,id,id⟩
  constructor
  · exact fun _ _ h => h.elim
  · intro s
    constructor <;> simp
  all_goals intros; contradiction

theorem unique_state :
    one.Satisfies (core seed) () ∧ (∀ p, ¬ SurvivesUntil seed p) ∧
      ∃ o : Order node, o.width = 2 ∧ ∀ p k, ¬ marked o p k := by
  obtain ⟨o,h,e⟩ := concrete_order
  exact ⟨satisfies (),eliminated,o,by simp [Order.width,h,e],unmarked o⟩

#print axioms pending_until
#print axioms pending_failure
#print axioms partial_labels
#print axioms unique_state
end ATL.Hintikka.Tests
