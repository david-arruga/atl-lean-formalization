import ATL.Completeness.FiniteModel
import ATL.Satisfiability.Tight
import ATL.Complexity.FlatRootTruth

/-! The bounded criterion is equivalent to finite tight satisfiability on the flat X fragment. There are no models with empty support. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {k p n : Nat} {S : Type}
variable {f : Tree k p} {σ : Fin k → Fin n} {x : Word} {Z : Profile n (tree f) → Word}

theorem backward {N : Nat} (l : k+1 ≤ N) (room : base (tree f)+base (tree f) ≤ N*N)
    (a : condition k p (tree f) N) : Flat.nextOnly f.decode ∧ f.decode.TightSatisfiable := by
  obtain ⟨x,_,d⟩ := a
  obtain ⟨_,_,u,⟨i,name⟩,root,g,_⟩ := d (List.replicate (N^3) false) (by simp)
  have flat := (checked_eq ..).mp u
  have pos := List.length_pos_of_mem ((f.mem_namedPlayers i).mpr ((named_eq ..).mp name))
  obtain ⟨σ,h,e,_⟩ := f.compact_exact pos
  rw [Formula.tight_iff pos h e]
  have answer (j : Profile f.namedPlayers.length (tree f)) :
      ∃ z y, speaks σ f j y ∧ accept k p (tree f) x y z := by
    obtain ⟨y,b,c⟩ := send σ f j l room
    obtain ⟨z,_,v⟩ := d y b
    exact ⟨z,y,c,v⟩
  let Z := fun j => (answer j).choose
  have r : ready σ f x Z := fun j => (answer j).choose_spec
  exact ⟨flat,finiteSatisfiable_of_satisfies pos f.decode.baseAtom (table _ f x Z)
    ((rootTruth h r g f [] flat (List.Subset.refl _)).mp root)⟩

theorem criterion (f : Tree k p) {N : Nat} (l : k+1 ≤ N) (room : p+(tree f).length < N)
    (two : 2 ≤ N) :
    condition k p (tree f) N ↔ Flat.nextOnly f.decode ∧ f.decode.TightSatisfiable := by
  have d : base (tree f)+base (tree f) ≤ N*N := by
    rw [← Nat.two_mul]
    exact Nat.mul_le_mul two (by unfold base; omega)
  refine ⟨backward l d,?_⟩
  rintro ⟨flat,n,σ,h,e,_,A,s,t⟩
  exact forward A.toModel h e A.players_pos s t flat room

end ATL.Complexity.FlatSAT
