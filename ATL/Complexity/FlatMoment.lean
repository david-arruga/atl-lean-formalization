import ATL.Complexity.FlatComplete

/-! One decisive instant preserves a flat until test in both directions. Equal sampled times are allowed. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}

def before (P Q : Nat → Prop) := ∃ i, Q i ∧ ∀ j < i, P j

def ordered (t : Nat → Nat) := ∀ i j, i ≤ j → t i ≤ t j

theorem earliest (P : Nat → Prop) (h : ∃ i, P i) : ∃ i, P i ∧ ∀ j < i, ¬ P j := by
  obtain ⟨i,a⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases b : ∃ j, j < i ∧ P j
    · obtain ⟨j,l,c⟩ := b
      exact ih j l c
    · exact ⟨i,a,fun j l c => b ⟨j,l,c⟩⟩

theorem event (P Q : Nat → Prop) {i : Nat} (hit : Q i ∨ ¬P i)
    (early : ∀ j < i, ¬(Q j ∨ ¬P j)) : before P Q ↔ Q i := by
  constructor
  · rintro ⟨r,q,p⟩
    by_cases l : r < i
    · exact (early r l (.inl q)).elim
    by_cases e : r = i
    · exact e ▸ q
    exact hit.resolve_right (fun g => g (p i (by omega)))
  · exact fun q => ⟨i,q,fun j l => Classical.byContradiction fun g => early j l (.inr g)⟩

theorem moment (P Q : Nat → Prop) :
    ∃ i, ∀ t : Nat → Nat, ordered t → (∃ j, t j = i) →
      (before (P ∘ t) (Q ∘ t) ↔ before P Q) := by
  by_cases b : ∃ i, Q i ∨ ¬P i
  · obtain ⟨i,h,l⟩ := earliest _ b
    refine ⟨i,fun t m d => ?_⟩
    obtain ⟨r,e,a⟩ := earliest _ d
    rw [event P Q h l,event (P ∘ t) (Q ∘ t) (i:=r)]
    · simp [e]
    · simpa only [Function.comp_apply,e] using h
    · intro j g
      have := m j r (by omega)
      have := a j g
      exact l (t j) (by omega)
  · exact ⟨0,fun _ _ _ => iff_of_false (fun ⟨_,q,_⟩ => b ⟨_,.inl q⟩)
      (fun ⟨_,q,_⟩ => b ⟨_,.inl q⟩)⟩

end ATL.Complexity.FlatSAT.Temporal
