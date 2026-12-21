import ATL.Complexity.Numbering

/-! Coordinate zero detects loss. The remaining coordinates form a
one-hot branch tag, all zero when there is no tag. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph
open ATL.Complexity

variable {α : Type} {r : Nat} (ids : Numbering α r)

def color (x : Bool × Option α) : Fin (r+1) → Bool :=
  fun i => match i with
    | ⟨0,_⟩ => x.1
    | ⟨j+1,h⟩ => x.2.map ids.encode == some ⟨j,Nat.lt_of_succ_lt_succ h⟩

theorem color_eq (x y : Bool × Option α) :
    x = y ↔ ∀ i, color ids x i = true ↔ color ids y i = true := by
  refine ⟨by rintro rfl i; rfl,fun h => ?_⟩
  apply Prod.ext
  · have e := h 0
    change x.1 = true ↔ y.1 = true at e
    exact Bool.eq_iff_iff.mpr e
  · have atTag (a : α) := h (ids.encode a).succ
    simp only [color,Fin.succ,Fin.eta] at atTag
    cases hx : x.2 with
    | none =>
      cases hy : y.2 with
      | none => rfl
      | some b => simpa [hx,hy] using (atTag b).mpr (by simp [hy])
    | some a =>
      have u := (atTag a).mp (by simp [hx])
      cases hy : y.2 with
      | none => simp [hy] at u
      | some b =>
        have e : ids.encode b = ids.encode a := by simpa [hy] using u
        simpa using congrArg (fun i => some (ids.decode i)) e.symm

end ATL.Encoding.Listed.Relation.ChoiceGraph
