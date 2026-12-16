import ATL.Complexity.NextDispatch

/-! A subprogram can return at a local halt while the caller remains
live. Preserve each legal tick up to that boundary. -/
namespace ATL.Complexity.PathEmbedding
open WordPath

variable {α β : Type} {A : Machine α} {M : Machine β} {B C : Nat}

structure Embeds (A : Machine α) (M : Machine β) (B C : Nat) (f : α → β) : Prop where
  live : ∀ s, A.halt s = false → M.halt (f s) = false
  legal : ∀ s, A.halt s = false → A.legal B s → M.legal C (f s)
  tick : ∀ s, A.halt s = false → M.tick (f s) = f (A.tick s)

theorem liftPath {f : α → β} (e : Embeds A M B C f)
    {s t : α} {n : Nat} (p : Path A B s n t) : Path M C (f s) n (f t) := by
  induction p with
  | refl => exact .refl _
  | step h l _ ih =>
    refine .step (e.live _ h) (e.legal _ h l) ?_
    rw [e.tick _ h]
    exact ih

end ATL.Complexity.PathEmbedding
