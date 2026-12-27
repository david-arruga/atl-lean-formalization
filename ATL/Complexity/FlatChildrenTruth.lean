import ATL.Complexity.FlatTable

/-! Propositional operands read successor labels without constraining further transitions. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {k p n : Nat} {S : Type}
variable {f : Tree k p} {σ : Fin k → Fin n} {x : Word} {Z : Profile n (tree f) → Word}

theorem childTruth (r : ready σ f x Z) (j : Profile n (tree f)) (g : Tree k p) (t : Word)
    (flat : Flat.propOnly g.decode) (sub : windows g t ⊆ windows f []) :
    value p (Z j) (putTree g t) ↔
      (table n f x Z).Satisfies (g.decode.renamePlayers σ) (some j) := by
  obtain ⟨_,_,a⟩ := r j
  have v : visit (law k p (Z j)) g t :=
    (visit_iff ..).mpr fun _ e => (allWindows _ f []).mp a.2.2.2.2.1 _ (sub e)
  clear sub
  induction g generalizing t with
  | atom i => exact (atomLaw ..).mp v
  | neg g ih =>
    rw [visit] at v
    exact ((negLaw ..).mp v.1).trans (not_congr (ih _ flat v.2))
  | disj g d ih jh =>
    rw [visit] at v
    exact ((disjLaw ..).mp v.1).trans (or_congr (ih _ flat.1 v.2.1) (jh _ flat.2 v.2.2))
  | _ => exact False.elim flat

end ATL.Complexity.FlatSAT
