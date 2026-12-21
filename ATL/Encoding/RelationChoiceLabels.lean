import ATL.Complexity.Numbering

/-! Coordinate zero detects loss. The remaining coordinates form a
one-hot branch tag, all zero when there is no tag. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph
open ATL.Complexity

variable {α : Type} {r : Nat} (ids : Numbering α r)

def color (x : Bool × Option α) : Fin (r+1) → Bool :=
  Fin.cases x.1 fun j => (x.2.map ids.encode == some j)

theorem color_eq (x y : Bool × Option α) :
    x = y ↔ ∀ i, color ids x i = true ↔ color ids y i = true := by
  refine ⟨by rintro rfl i; rfl,fun h => ?_⟩
  apply Prod.ext
  · have e := h 0
    simp only [color,Fin.cases_zero] at e
    exact Bool.eq_iff_iff.mpr e
  · have atTag (a : α) := h (ids.encode a).succ
    cases hx : x.2 with
    | none =>
      cases hy : y.2 with
      | none => rfl
      | some b => simpa [color,hx,hy] using (atTag b).mpr (by simp [color,hy])
    | some a =>
      have u := (atTag a).mp (by simp [color,hx])
      cases hy : y.2 with
      | none => simp [color,hy] at u
      | some b =>
        have e : ids.encode b = ids.encode a := by simpa [color,hy] using u
        simpa using congrArg (fun i => some (ids.decode i)) e.symm

end ATL.Encoding.Listed.Relation.ChoiceGraph
