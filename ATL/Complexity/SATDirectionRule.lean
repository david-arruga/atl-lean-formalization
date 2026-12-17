import ATL.Complexity.SATDirectionRun

/-! On a typed row, an unfulfilled claim forces its pending
continuation. Two label queries therefore suffice for the local part. -/
namespace ATL.Complexity.SATDirectionRule
open Encoding SATWitnessPort TypeElimination Voting

variable (x : FormulaInput) (e : Eventuality x.players x.atoms)
  (rs : List (SATSlotRule.Row x)) (i : Fin rs.length)

theorem inside (h : SATSite.At x o (target x e).2) : (target x e).2 ∈ closure x.tree := by
  obtain ⟨j,eq,_⟩ := SATDirectionTarget.index x e o h
  have mem := List.getElem_mem (l := slots x.tree) j.isLt
  rw [eq] at mem
  exact closure_closed x.tree _ ((mem_slots ..).mp mem) _ (by simp [obligations,target])

theorem pending (typed : IsType x.tree (· ∈ rs[i.val]))
    (yes : e.claim ∈ rs[i.val]) (no : e.goal ∉ rs[i.val]) : e.pending rs[i.val] = true := by
  cases e with
  | reach c a b =>
    have rule := typed.rules _ (typed.subset _ yes)
    exact decide_eq_true ((Iff.mp rule yes).resolve_left no)
  | escape c a =>
    have mem : InputFormula.always c a ∈ closure x.tree :=
      closure_closed x.tree _ (typed.subset _ yes) _ (by simp [Eventuality.claim,obligations])
    have ia : a ∈ closure x.tree := closure_closed x.tree _ mem _ (by simp [obligations])
    have ix : InputFormula.next c (.always c a) ∈ closure x.tree :=
      closure_closed x.tree _ mem _ (by simp [obligations])
    have ha : a ∈ rs[i.val] := Classical.byContradiction fun h => no ((opposite_label typed ia).mpr h)
    have ng : InputFormula.always c a ∉ rs[i.val] :=
      fun g => (Iff.mp (typed.rules _ (typed.subset _ yes)) g) yes
    have nx := (opposite_label typed ix).mpr (fun t => ng (Iff.mpr (typed.rules _ mem) ⟨ha,t⟩))
    exact decide_eq_true nx

theorem update (typed : IsType x.tree (· ∈ rs[i.val])) (prev : Word) :
    SATWitnessLayers.update x e rs prev i =
      (decide (e.claim ∈ rs[i.val]) && (decide (e.goal ∈ rs[i.val]) ||
        SATWitnessPending.all x e (SATWitnessChildren.child x rs prev i))) := by
  rw [← SATWitnessPass.agrees x e rs prev i typed.subset,SATWitnessPass.test]
  by_cases a : e.claim ∈ rs[i.val]
  · by_cases b : e.goal ∈ rs[i.val]
    · simp [b]
    · simp [pending x e rs i typed a b]
  · simp [a]

end ATL.Complexity.SATDirectionRule
