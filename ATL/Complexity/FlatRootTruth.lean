import ATL.Complexity.FlatChildrenTruth

/-! Truth at the initial state, including arbitrary Boolean combinations of the strategic occurrences. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {k p n : Nat} {S : Type}
variable {f : Tree k p} {σ : Fin k → Fin n} {x : Word} {Z : Profile n (tree f) → Word}

theorem rootTruth (h : f.decode.Faithful σ) (r : ready σ f x Z)
    (a : coherent k p (tree f) x) (g : Tree k p) (t : Word)
    (flat : Flat.nextOnly g.decode) (sub : windows g t ⊆ windows f []) :
    value p x (putTree g t) ↔
      (table n f x Z).Satisfies (g.decode.renamePlayers σ) none := by
  induction g generalizing t with
  | atom i => exact (atomLaw ..).mp ((allWindows _ f []).mp a _ (sub (atRoot ..)))
  | neg g ih =>
    rw [(negLaw ..).mp ((allWindows _ f []).mp a _ (sub (atRoot ..))),
      ih _ flat (fun _ l => sub (List.mem_cons.mpr (.inr l)))]
    rfl
  | disj g d ih jh =>
    rw [(disjLaw ..).mp ((allWindows _ f []).mp a _ (sub (atRoot ..))),
      ih _ flat.1 (fun _ l => sub (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl l))))),
      jh _ flat.2 (fun _ l => sub (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr l)))))]
    rfl
  | next c g ih =>
    rw [InputFormula.decode,Formula.renamePlayers,Model.satisfies_next_iff_cpre]
    have d := sub (atRoot ..)
    have m : modal (putTree (.next c g) t) := rfl
    have e := tableStep h r d m ((table n f x Z).Satisfies (g.decode.renamePlayers σ)) (by
      intro j
      rw [body_eq]
      exact childTruth r j g t flat (fun _ l => sub (List.mem_cons.mpr (.inr l))))
    rwa [owner,member_eq] at e
  | _ => exact False.elim flat

end ATL.Complexity.FlatSAT
