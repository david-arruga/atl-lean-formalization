import ATL.Complexity.FlatInterior

/-! A truth certificate satisfies every Boolean gate. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {k p : Nat}
open ATSPromise.Syntax
variable {n : Nat} {S : Type} (σ : Fin k → Fin n) (M : Model (Fin n) S (Fin p))

theorem coherent_record (s : S) {f : Tree k p} {N : Nat} (h : p+(tree f).length < N) :
    coherent k p (tree f) (record σ M s (tree f) N) := by
  refine (allWindows _ f []).mpr ?_
  intro u a
  obtain ⟨g,r,rfl,d⟩ := inside a
  have eq (b : Tree k p) (t : Word) (e : putTree b t ∈ windows g r) :=
    (recordValue σ M s h (d e)).trans (means_eq σ M s b t)
  cases g with
  | atom i =>
    rw [atomLaw,eq _ _ (atRoot _ _),recordLabel _ _ _ _ h]
    rfl
  | neg g =>
    rw [negLaw,eq _ _ (atRoot _ _),eq g r (by simp [windows,atRoot])]
    rfl
  | disj g j =>
    rw [disjLaw,eq _ _ (atRoot _ _),eq g _ (by simp [windows,atRoot]),eq j r (by simp [windows,atRoot])]
    rfl
  | _ => simp [law,tagAt,putTree]

end ATL.Complexity.FlatSAT
