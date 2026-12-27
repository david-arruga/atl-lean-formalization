import ATL.Satisfiability.BlockPaper

/-! Equisatisfiability in the implication and falsity presentation.
The semantic alphabet can be arbitrary. The timed binary interface
uses the project's numbered formulas and explicit masks. -/
namespace ATL.Block.Paper
open Model.Moore
variable {B : Type} {k : Nat}

def Sat (_pos : 0 < k) (f : Expr (Fin k) B) : Prop :=
  ∃ (S : Type) (F : Frame k S) (V : S → B → Prop) (s : S),
    holds (F.model V).toGame V f s

theorem lower_sat (pos : 0 < k) (f : Expr (Fin k) B) :
    ConcurrentSat pos (lower f) ↔ Sat pos f := by
  constructor
  · rintro ⟨S,F,W,s,h⟩
    let V := fun t b => W t (some b)
    rw [lower_truth (F.model W) V (fun _ _ => rfl)] at h
    exact ⟨S,F,V,s,h⟩
  · rintro ⟨S,F,V,s,h⟩
    let W := fun t (b : Option B) => b.elim False (V t)
    refine ⟨S,F,W,s,?_⟩
    rw [lower_truth (F.model W) V (fun _ _ => rfl)]
    exact h

theorem raise_sat (pos : 0 < k) (f : Formula (Fin k) B) :
    Sat pos (raise f) ↔ ConcurrentSat pos f := by
  constructor
  · rintro ⟨S,F,V,s,h⟩
    refine ⟨S,F,V,s,?_⟩
    rw [← raise_truth]
    exact h
  · rintro ⟨S,F,V,s,h⟩
    refine ⟨S,F,V,s,?_⟩
    exact Eq.mpr (congrFun (raise_truth (F.model V) f) s) h

noncomputable def one (f : Expr (Fin k) B) : Expr (Fin k) (Fin 1) :=
  raise (named (lower f))

theorem equivalent (pos : 0 < k) (f : Expr (Fin k) B) :
    Sat pos (one f) ↔ Sat pos f := by
  rw [one,raise_sat,named_iff,lower_sat]

theorem length (f : Expr (Fin k) B) :
    nodes (one f) ≤ 3*((2*(5*nodes f)+21)*(5*nodes f)+26*(5*nodes f)+59) := by
  have a := lower_size f
  apply Nat.le_trans (raise_size _)
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (named_size _)
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul (by omega) a) (by omega)) _

end ATL.Block.Paper
