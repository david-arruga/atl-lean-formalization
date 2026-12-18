import ATL.Model.Effectivity
import ATL.Game.Always
import ATL.Game.Until

/-! Classical ATL on playable models (GJ04, GJT13 Remark 2).
The fixed points quantify over all predicates, including on infinite carriers. -/
namespace ATL

structure PlayableModel (Agent S Atom : Type) where
  power : S → Effectivity Agent S
  laws : ∀ s, (power s).Playable
  label : S → Atom → Prop

namespace PlayableModel
variable {Agent S Atom : Type} (M : PlayableModel Agent S Atom)
variable (A : Agent → Prop) (P Q : S → Prop)

def pre (X : S → Prop) (s : S) := M.power s A X

def always (s : S) :=
  ∃ I : S → Prop, I s ∧ ∀ t, I t → P t ∧ M.pre A I t

def step (Y : S → Prop) (s : S) := Q s ∨ (P s ∧ M.pre A Y s)

def untilRegion (s : S) :=
  ∀ Y : S → Prop, (∀ t, M.step A P Q Y t → Y t) → Y s

theorem always_unfold (s : S) :
    M.always A P s ↔ P s ∧ M.pre A (M.always A P) s := by
  constructor
  · rintro ⟨I, hi, inv⟩
    exact ⟨(inv s hi).1, (M.laws s).mono (fun t ht => ⟨I, ht, inv⟩) (inv s hi).2⟩
  · intro h
    refine ⟨fun t => P t ∧ M.pre A (M.always A P) t, h, fun t ht => ⟨ht.1, ?_⟩⟩
    apply (M.laws t).mono _ ht.2
    rintro u ⟨I, hi, inv⟩
    exact ⟨(inv u hi).1, (M.laws u).mono (fun v hv => ⟨I, hv, inv⟩) (inv u hi).2⟩

theorem step_mono {X Y : S → Prop} (sub : ∀ t, X t → Y t) {s}
    (h : M.step A P Q X s) : M.step A P Q Y s :=
  h.imp_right fun hp => ⟨hp.1, (M.laws s).mono sub hp.2⟩

theorem until_unfold (s : S) :
    M.untilRegion A P Q s ↔ M.step A P Q (M.untilRegion A P Q) s := by
  have closed (t) (ht : M.step A P Q (M.untilRegion A P Q) t) : M.untilRegion A P Q t :=
    fun Y hy => hy t (M.step_mono A P Q (fun _ hu => hu Y hy) ht)
  exact ⟨fun h => h _ (fun _ => M.step_mono A P Q closed), closed s⟩

theorem localize {I X : S → Prop} {s} (inv : M.pre (fun _ => False) I s) :
    M.pre A X s ↔ M.pre A (fun t => I t ∧ X t) s :=
  ⟨(M.laws s).restrict inv, (M.laws s).mono (fun _ h => h.2)⟩

abbrev everywhere := M.always (fun _ => False)

theorem guarded_always (θ : S → Prop) (s : S)
    (premise : M.everywhere (fun t => θ t → P t ∧ M.pre A θ t) s) :
    M.everywhere (fun t => θ t → M.always A P t) s := by
  obtain ⟨I, hi, inv⟩ := premise
  refine ⟨I, hi, fun t ht => ⟨fun hθ => ?_, (inv t ht).2⟩⟩
  refine ⟨fun u => I u ∧ θ u, ⟨ht, hθ⟩, ?_⟩
  rintro u ⟨hu, h⟩
  obtain ⟨holds, keep⟩ := (inv u hu).1 h
  exact ⟨holds, (M.localize A (inv u hu).2).mp keep⟩

theorem guarded_until (θ : S → Prop) (s : S)
    (premise : M.everywhere (fun t => M.step A P Q θ t → θ t) s) :
    M.everywhere (fun t => M.untilRegion A P Q t → θ t) s := by
  obtain ⟨I, hi, inv⟩ := premise
  refine ⟨I, hi, fun t ht => ⟨fun win => ?_, (inv t ht).2⟩⟩
  apply win (fun u => I u → θ u) _ ht
  intro u step hu
  apply (inv u hu).1
  rcases step with hit | ⟨guard, keep⟩
  · exact .inl hit
  · exact .inr ⟨guard, (M.laws u).mono (fun _ h => h.2 h.1)
      ((M.localize A (inv u hu).2).mp keep)⟩

def sat : Formula Agent Atom → S → Prop
  | .atom p, s => M.label s p
  | .neg f, s => ¬ sat f s
  | .disj f g, s => sat f s ∨ sat g s
  | .next C f, s => M.pre C (sat f) s
  | .always C f, s => M.always C (sat f) s
  | .until C f g, s => M.untilRegion C (sat f) (sat g) s

end PlayableModel

namespace Model
variable {Agent S Atom : Type} (M : Model Agent S Atom)

def inducedPowers : PlayableModel Agent S Atom :=
  ⟨M.powers, M.playable, M.label⟩

theorem induced_truth (f : Formula Agent Atom) :
    M.inducedPowers.sat f = M.Satisfies f := by
  induction f with
  | atom => rfl
  | neg f ih => funext s; rw [PlayableModel.sat, ih]; rfl
  | disj f g ih jh => funext s; rw [PlayableModel.sat, ih, jh]; rfl
  | next A f ih =>
    funext s
    rw [PlayableModel.sat, ih, M.satisfies_next_iff_cpre]
    rfl
  | always A f ih =>
    funext s
    rw [PlayableModel.sat, ih]
    apply propext
    constructor
    · rintro ⟨I, hi, inv⟩
      exact M.safe_of_invariant A _ I inv s hi
    · exact fun h => ⟨M.safe A (M.Satisfies f), h, fun _ => M.safe_postfixed⟩
  | «until» A f g ih jh =>
    funext s
    rw [PlayableModel.sat, ih, jh]
    apply propext
    exact ⟨fun h => h (M.reachUntil A (M.Satisfies f) (M.Satisfies g))
      (fun t => (M.reachUntil_unfold _ _ _ t).mpr),
      fun win Y hy => M.reachUntil_induction A _ _ Y hy win⟩

end Model
end ATL
