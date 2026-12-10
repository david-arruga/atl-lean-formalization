import ATL.Model.Substitution
import ATL.Model.Bisimulation
import ATL.Game.Reachability

/-! Local replacement of equivalents. A context uses an extra atom for the
hole and retains access to every original atom. -/
namespace ATL.Formula

variable {Agent Atom : Type}

/-- Fill every marked occurrence (none), preserving ordinary atoms (some). -/
def plug (K : Formula Agent (Option Atom)) (f : Formula Agent Atom) :=
  K.subst (fun a => a.elim f Formula.atom)

private theorem plug_lift (f g : Formula Agent Atom) :
    (f.subst (fun a => Formula.atom (some a))).plug g = f := by
  unfold plug
  rw [subst_comp]
  exact subst_atom_id f

end ATL.Formula

namespace ATL.Model

variable {Agent State Atom B : Type} (M : Model Agent State Atom)

/-- Changing the valuation outside the reachable region preserves truth at the root. -/
theorem satisfies_revalue_of_reachable (s : State) (V W : State → B → Prop)
    (agree : ∀ t, M.Reachable s t → ∀ a, V t a ↔ W t a) (f : Formula Agent B) :
    (M.revalue V).Satisfies f s ↔ (M.revalue W).Satisfies f s := by
  let R (u v : State) := u = v ∧ M.Reachable s u
  have forth : M.MatchesMoves M.toGame R := by
    rintro u v ⟨rfl, hu⟩ C m
    refine ⟨m, ?_⟩
    rintro _ ⟨j, compat, rfl⟩
    exact ⟨_, ⟨j, compat, rfl⟩, rfl, hu.step j⟩
  have bis : AlternatingBisimulation (M.revalue V) (M.revalue W) R := {
    atoms := by rintro u _ ⟨rfl,hu⟩; exact agree u hu
    forth := forth
    back := by
      have symm : (fun v u => R u v) = R := by
        funext u v; apply propext; constructor <;> rintro ⟨rfl,h⟩ <;> exact ⟨rfl,h⟩
      rw [symm]; exact forth }
  exact bis.satisfies_iff f ⟨rfl, .refl⟩

theorem satisfies_subst_congr_reachable (s : State) (σ τ : B → Formula Agent Atom)
    (agree : ∀ t, M.Reachable s t → ∀ a, M.Satisfies (σ a) t ↔ M.Satisfies (τ a) t)
    (K : Formula Agent B) : M.Satisfies (K.subst σ) s ↔ M.Satisfies (K.subst τ) s := by
  rw [M.satisfies_subst, M.satisfies_subst]
  exact M.satisfies_revalue_of_reachable s _ _ agree K

/-- Agreement throughout the reachable region is exactly interchangeability
in all ATL contexts at s. For necessity the context compares its hole with
a fixed copy of f under the universal modality. -/
theorem replacement_iff_reachable (s : State) (f g : Formula Agent Atom) :
    (∀ K : Formula Agent (Option Atom), M.Satisfies (K.plug f) s ↔ M.Satisfies (K.plug g) s) ↔
      ∀ t, M.Reachable s t → (M.Satisfies f t ↔ M.Satisfies g t) := by
  constructor
  · intro all
    let fixed := f.subst (fun a => Formula.atom (some a))
    let K := ((Formula.atom none).equiv fixed).everywhere
    have test (h : Formula Agent Atom) :
        M.Satisfies (K.plug h) s ↔ ∀ t, M.Reachable s t → (M.Satisfies h t ↔ M.Satisfies f t) := by
      change M.Satisfies (.always (fun _ => False) (h.equiv (fixed.plug h))) s ↔ _
      rw [Formula.plug_lift, M.satisfies_empty_always_iff_reachable]
      simp only [M.satisfies_equiv]
    have right := (test g).mp ((all K).mp ((test f).mpr (fun _ _ => Iff.rfl)))
    exact fun t ht => (right t ht).symm
  · intro agree K
    apply M.satisfies_subst_congr_reachable
    intro t ht a
    cases a with
    | none => exact agree t ht
    | some _ => exact Iff.rfl

end ATL.Model
