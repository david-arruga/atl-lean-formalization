import ATL.Complexity.SATBankRound

/-! The row test obligation is stated with the actual dense index.
The old vector remains readable at every cell, including earlier
slots whose replacement has already been computed. -/
namespace ATL.Complexity.SATLiveIndex
open Encoding SATLive SATChoices SATScatter SATTableCounter SATBankTape
open SATCanvas SATIntervals TypeElimination DecisionLink

variable (x : FormulaInput) (v : Word)

theorem index {j : Nat} {w : Word} (h : v[j]? = some true)
    (e : (masks (dim x))[j]? = some w) :
    ∃ i : Fin (rows x v).length, i.val = rank v j ∧
      (rows x v)[i.val] = pick (closure x.tree) w ∧
      (step x v)[j]? = some (passes x.tree (rows x v) i) := by
  have a := live_row x v j h
  rw [e,Option.map_some] at a
  obtain ⟨le,eq⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨lt,b⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨⟨_,le⟩,rfl,eq,?_⟩
  rw [step,slot _ _ _ lt,b,Bool.true_and,decisions,List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using le : rank v j < (List.finRange (rows x v).length).length)]
  simp

theorem member {j : Nat} {w : Word} {i : Fin (rows x v).length}
    (h : v[j]? = some true) (e : (masks (dim x))[j]? = some w)
    (hi : i.val = rank v j) (f : InputFormula x.players x.atoms) :
    f ∈ (rows x v)[i.val] ↔ payload f ∈ (pick (closure x.tree) w).map payload := by
  obtain ⟨k,hk,eq,_⟩ := index x v h e
  have same : i = k := Fin.ext (hi.trans hk.symm)
  subst i
  rw [eq]
  simp [payload_inj]

variable {m : Nat} (M : Machine m space) (C : Nat)

def RowTest := ∀ (u w : Word) (i : Fin (rows x v).length),
  v[u.length]? = some true → (masks (dim x))[u.length]? = some w →
  i.val = rank v u.length →
  ∃ t ≤ C, Call M (-3) (atRow x w v u) t (passes x.tree (rows x v) i) (-3) (atRow x w v u)

theorem round (h : RowTest x v M C) (ok : Fits x v) :
    ∃ t ≤ SATBankRound.budget (encodeFormula x).length v.length C,
      Call (SATBankRound.machine M) (-3) (SATBankRound.ready x v) t (v != step x v)
        (-3) (SATBankRound.ready x (step x v)) := by
  apply SATBankRound.call M x v _ C _ (dead x v) (SATScatter.length ..) ok
  intro u w _ e live
  obtain ⟨i,hi,_,p⟩ := index x v live e
  rw [p,Option.getD_some]
  exact h u w i live e hi

end ATL.Complexity.SATLiveIndex
