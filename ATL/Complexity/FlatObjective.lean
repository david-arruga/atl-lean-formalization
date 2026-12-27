import ATL.Complexity.FlatSample

/-! Four path objectives. Negation in the Release clause is inside the strategic modality. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}

inductive Kind where
  | step | globally | reach | release

def watch : Kind → (Nat → Prop) → (Nat → Prop) → Prop
  | .step, P, _ => P 1
  | .globally, P, _ => ¬ before (fun _ => True) (fun i => ¬ P i)
  | .reach, P, Q => before P Q
  | .release, P, Q => ¬ before (fun i => ¬ P i) (fun i => ¬ Q i)

theorem always_iff (P Q : Nat → Prop) : watch .globally P Q ↔ ∀ i, P i := by
  simp [watch,before]

theorem release_iff (P Q : Nat → Prop) :
    watch .release P Q ↔ ∀ i, (∀ j < i, ¬ P j) → Q i := by
  simp only [watch,before,not_exists]
  exact forall_congr' fun i => ⟨fun h a => Classical.byContradiction fun b => h ⟨b,a⟩,
    fun h ⟨b,a⟩ => b (h a)⟩

theorem retain (D : Kind) (P Q : Nat → Prop) :
    ∃ i, ∀ t : Nat → Nat, ordered t → t 1 = 1 → (∃ j, t j = i) →
      (watch D (P ∘ t) (Q ∘ t) ↔ watch D P Q) := by
  cases D with
  | step => exact ⟨1,fun t _ h _ => by simp [watch,h]⟩
  | globally =>
    obtain ⟨i,a⟩ := moment (fun _ => True) (fun j => ¬P j)
    exact ⟨i,fun t m _ e => not_congr (a t m e)⟩
  | reach =>
    obtain ⟨i,a⟩ := moment P Q
    exact ⟨i,fun t m _ e => a t m e⟩
  | release =>
    obtain ⟨i,a⟩ := moment (fun j => ¬P j) (fun j => ¬Q j)
    exact ⟨i,fun t m _ e => not_congr (a t m e)⟩

def shortBefore (N : Nat) (P Q : Nat → Prop) :=
  ∃ i : Fin N, Q i.val ∧ ∀ j : Fin N, j.val < i.val → P j.val

def short : Kind → Nat → (Nat → Prop) → (Nat → Prop) → Prop
  | .step, _, P, _ => P 1
  | .globally, d, P, _ => ¬ shortBefore d (fun _ => True) (fun i => ¬P i)
  | .reach, d, P, Q => shortBefore d P Q
  | .release, d, P, Q => ¬ shortBefore d (fun i => ¬P i) (fun i => ¬Q i)

end ATL.Complexity.FlatSAT.Temporal
