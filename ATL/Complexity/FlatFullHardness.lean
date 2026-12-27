import ATL.Complexity.FlatFullMembership

/-! The same timed writer works for both grammars. Its outputs use no binary temporal operator. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}
open ATSPromise.Syntax
variable (R : Bool)

theorem same {f : Tree k p} (l : Flat.nextOnly f.decode) (σ : Fin k → Fin n)
    (M : Model (Fin n) S (Fin p)) : eval R σ M f = eval false σ M f := by
  induction f with
  | atom i => rfl
  | neg g ih => funext s; simp only [eval,ih l]
  | disj g j ih jh => funext s; simp only [eval,ih l.1,jh l.2]
  | next c g ih => funext s; simp only [eval,ih (prop_next g l)]
  | _ => exact False.elim l

theorem includedX {f : Tree k p} (l : Flat.nextOnly f.decode) : flat R f := by
  induction f with
  | atom i => trivial
  | neg g ih => exact ih l
  | disj g j ih jh => exact ⟨ih l.1,jh l.2⟩
  | next c g ih => exact l
  | _ => exact False.elim l

theorem onX (x : FormulaInput) (l : Flat.nextOnly x.tree.decode) :
    language R (encodeFormula x) ↔ FlatSAT.language (encodeFormula x) := by
  rw [onInput,FlatSAT.onInput,and_iff_right (includedX R l),and_iff_right l,← tight_original]
  unfold tight
  simp only [same R l]

theorem print_iff {m : Nat} (f : CNF.Form m) (b : p+n ≤ m) (z : 0 < n) :
    language R (print p n f b z) ↔ holds p n f := by
  rw [← FlatSAT.print_iff f b z]
  unfold print output
  apply onX
  dsimp only
  rw [query_decode]
  exact Flat.flat _ _ (matrixProp ..)

theorem hardness {L : Language} (h : InSigma3P L) : HardWriter.Reduces L (language R) := by
  obtain ⟨V,s,j,u,⟨e,n,a,T,dec⟩,g⟩ := h
  refine ⟨_,timed T s j u e,fun w => ?_⟩
  obtain ⟨f,c⟩ := horizon s j u e w.length
  unfold writer
  rw [print_iff]
  exact (tableau T dec w f c).trans (g w).symm

theorem complete : InSigma3P (language R) ∧ ∀ L, InSigma3P L → HardWriter.Reduces L (language R) :=
  ⟨membership R,fun _ => hardness R⟩

end ATL.Complexity.FlatSAT.Temporal
