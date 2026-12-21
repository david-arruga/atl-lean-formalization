import ATL.Model.CoalitionFamily
import ATL.Model.StrategicDual

/-! Positive normal form for the next fragment of AHKV98, pp. 13–14.
Keep the family of dual operators independent of the positive family. -/
namespace ATL.Formula
variable {Agent Atom : Type}

inductive PositiveNext (F B : (Agent → Prop) → Prop) : Formula Agent Atom → Prop
  | pos (p) : PositiveNext F B (.atom p)
  | neg (p) : PositiveNext F B (.neg (.atom p))
  | both {f g} : PositiveNext F B f → PositiveNext F B g → PositiveNext F B (.conj f g)
  | either {f g} : PositiveNext F B f → PositiveNext F B g → PositiveNext F B (.disj f g)
  | move {C f} : F C → PositiveNext F B f → PositiveNext F B (.next C f)
  | dual {C f} : B C → PositiveNext F B f → PositiveNext F B (.dualNext C f)

variable {F B : (Agent → Prop) → Prop} {f : Formula Agent Atom}

theorem supported_next (h : PositiveNext F B f) :
    f.NextOnly ∧ f.SupportedBy F B := by
  induction h with
  | pos | neg => exact ⟨trivial,trivial⟩
  | both _ _ a b | either _ _ a b => exact ⟨⟨a.1,b.1⟩,a.2,b.2⟩
  | move c _ a | dual c _ a => exact ⟨a.1,c,a.2⟩

/-- Syntactic dualization exchanges both strategic families and leaves
negation only on literals. Equivalence is uniform over all models. -/
theorem opposite_next (h : PositiveNext F B f) :
    ∃ g, PositiveNext B F g ∧ ∀ {S : Type} (M : Model Agent S Atom) s,
      M.Satisfies g s ↔ ¬ M.Satisfies f s := by
  induction h with
  | pos p => exact ⟨_,.neg p,fun _ _ => Iff.rfl⟩
  | neg p => exact ⟨_,.pos p,fun _ _ => Classical.not_not.symm⟩
  | @both f g _ _ a b =>
    obtain ⟨x,hx,u⟩ := a
    obtain ⟨y,hy,v⟩ := b
    refine ⟨_,.either hx hy,fun M s => ?_⟩
    rw [M.satisfies_conj]
    change (M.Satisfies x s ∨ M.Satisfies y s) ↔ _
    rw [u,v]
    by_cases e : M.Satisfies f s <;> simp [e]
  | @either f g _ _ a b =>
    obtain ⟨x,hx,u⟩ := a
    obtain ⟨y,hy,v⟩ := b
    refine ⟨_,.both hx hy,fun M s => ?_⟩
    rw [M.satisfies_conj,u,v]
    exact not_or.symm
  | @move C f c _ a =>
    obtain ⟨x,hx,u⟩ := a
    refine ⟨_,.dual c hx,fun M s => ?_⟩
    change (¬ M.Satisfies (.next C (.neg x)) s) ↔ _
    rw [M.satisfies_next_iff_cpre,M.satisfies_next_iff_cpre]
    have e : M.Satisfies (.neg x) = M.Satisfies f := by
      funext t
      exact propext ((not_congr (u M t)).trans Classical.not_not)
    rw [e]
  | @dual C f c _ a =>
    obtain ⟨x,hx,u⟩ := a
    refine ⟨_,.move c hx,fun M s => ?_⟩
    change _ ↔ ¬ ¬ M.Satisfies (.next C (.neg f)) s
    rw [Classical.not_not,M.satisfies_next_iff_cpre,M.satisfies_next_iff_cpre]
    have e : M.Satisfies x = M.Satisfies (.neg f) := funext fun t => propext (u M t)
    rw [e]

end ATL.Formula
