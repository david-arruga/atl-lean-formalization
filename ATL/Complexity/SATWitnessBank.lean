import ATL.Complexity.SATWitnessLayers

/-! Scatter the dense witness bits into the original subset addresses.
A parent may be live even when its own previous bit is false. -/
namespace ATL.Complexity.SATWitnessBank
open Encoding SATChoices SATLive SATScatter SATWitnessChildren TypeElimination.Voting

theorem filter_pick {α : Type} (xs : List α) (ds : Word) (len : ds.length = xs.length) :
    ((List.finRange xs.length).filter fun j => SATWitnessChildren.read ds j.val).map
      (fun j => xs[j.val]) = pick xs ds := by
  induction xs generalizing ds with
  | nil => simp at len; subst ds; rfl
  | cons a xs ih =>
    cases ds with
    | nil => simp at len
    | cons b ds =>
      have h := ih ds (by simpa using len)
      cases b <;> simp [List.finRange_succ,List.filter_map,List.map_map,Function.comp_def,
        SATWitnessChildren.read,pick] at h ⊢ <;> exact h

variable (x : FormulaInput) (v prev : Word)

theorem restrict (len : prev.length = (rows x v).length) :
    rows x (scatter v prev) = bank x (rows x v) prev := by
  rw [bank,filter_pick _ _ len]
  exact compose _ _ _ len

theorem live {j : Nat} (h : (scatter v prev)[j]? = some true) : v[j]? = some true := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  rw [SATScatter.length] at lt
  rw [slot _ _ _ lt] at h
  rw [List.getElem?_eq_getElem lt,(Bool.and_eq_true _ _ |>.mp (Option.some.inj h)).1]

theorem lookup (e : Eventuality x.players x.atoms) (h : Nat) (d p : Word)
    (i : Fin (rows x v).length) (cur : SATLiveChecks.Current x v d p i) :
    (scatter v (SATWitnessLayers.buffers x e (rows x v) h).1)[d.length]? =
      some (Eventuality.layer x.tree e (rows x v) h i) := by
  obtain ⟨lt,b⟩ := List.getElem?_eq_some_iff.mp cur.live
  rw [slot _ _ _ lt,b,Bool.true_and,← cur.index,← SATWitnessLayers.layer]
  rfl

end ATL.Complexity.SATWitnessBank
