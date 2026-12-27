import ATL.Complexity.FlatBranch

/-! A path objective in the finite chain model reduces exactly to forcing the desired profiles at the root. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}
variable (d : 2 ≤ N) {f : Tree k p} {x : Word} {Z : Profile n (tree f) → Word}

theorem force (A : Fin n → Prop) (W : (Nat → Node n (tree f) N) → Prop) :
    (chain d n f x Z).Enforces A none W ↔
      ∃ m : (arena n (tree f)).CoalitionMove A none,
        ∀ j : Profile n (tree f), (arena n (tree f)).Compatible A none m j → W (route d j) := by
  let M := chain d n f x Z
  constructor
  · rintro ⟨F,h⟩
    refine ⟨F [] none,fun j c => ?_⟩
    have e : M.moveOutcome A none (F [] none) (route d j 1) := ⟨j,c,rfl⟩
    obtain ⟨v,a,b⟩ := M.extend_first F e
    rw [← follows d (legal_of M none a) j b]
    exact h v a
  · rintro ⟨m,h⟩
    refine ⟨fun _ _ => m,fun v a => ?_⟩
    have e := a.2 0
    rw [a.1] at e
    obtain ⟨j,c,b⟩ := e
    rw [follows d (legal_of M none a) j b.symm]
    exact h j c

end ATL.Complexity.FlatSAT.Temporal
