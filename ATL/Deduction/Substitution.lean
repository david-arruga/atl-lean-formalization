import ATL.Model.Replacement
import ATL.Model.Substitution
import ATL.Completeness.FiniteModel

namespace ATL

/-- Finite validity is closed under uniform substitution, including changes
of atomic signature. Only the valuation of the finite table changes. -/
theorem FiniteValid.subst {k a b : Nat} {f : Formula (Fin k) (Fin a)} (valid : FiniteValid f)
    (σ : Fin a → Formula (Fin k) (Fin b)) : FiniteValid (f.subst σ) := by
  intro q G s
  let V := fun t p => G.toModel.Satisfies (σ p) t
  let H : FiniteCGS k q a := { G with label := V }
  rw [G.toModel.satisfies_subst]
  exact valid H s

/-- Admissibility for the premise-free Hilbert calculus over finite signatures. -/
theorem Derivable.uniform_subst {k a b : Nat} (players : 0 < k) {p : Fin a} (base : Fin b)
    {f : Formula (Fin k) (Fin a)} (h : Derivable p f) (σ : Fin a → Formula (Fin k) (Fin b)) :
    Derivable base (f.subst σ) :=
  (finiteValid_iff_derivable players base _).mp (FiniteValid.subst (f := f) h.sound σ)

/-- A provable equivalence can be replaced inside any classical ATL context. -/
theorem Derivable.replace_equiv {k a : Nat} (players : 0 < k) {p : Fin a}
    {f g : Formula (Fin k) (Fin a)} (h : Derivable p (f.equiv g))
    (K : Formula (Fin k) (Option (Fin a))) : Derivable p ((K.plug f).equiv (K.plug g)) := by
  apply (finiteValid_iff_derivable players p _).mp
  intro q G s
  apply (G.toModel.satisfies_equiv ..).mpr
  exact (G.toModel.replacement_iff_reachable s f g).mpr
    (fun t _ => (G.toModel.satisfies_equiv ..).mp (h.sound G t)) K

end ATL
