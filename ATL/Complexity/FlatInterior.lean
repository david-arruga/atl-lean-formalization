import ATL.Complexity.FlatTruth

/-! Every visited subtree retains all its own windows, even when it is a left operand. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {k p : Nat}
open ATSPromise.Syntax

theorem inside {f : Tree k p} {r w : Word} (h : w ∈ windows f r) :
    ∃ (g : Tree k p) (t : Word), w = putTree g t ∧ windows g t ⊆ windows f r := by
  induction f generalizing r with
  | atom a =>
    simp [windows] at h
    exact ⟨_,_,h,List.Subset.refl _⟩
  | neg f ih | next _ f ih | always _ f ih =>
    rcases List.mem_cons.mp h with e|e
    · exact ⟨_,_,e,List.Subset.refl _⟩
    obtain ⟨g,t,u,v⟩ := ih e
    exact ⟨g,t,u,fun _ a => List.mem_cons.mpr (.inr (v a))⟩
  | disj f g ih jh | «until» _ f g ih jh =>
    rcases List.mem_cons.mp h with e|e
    · exact ⟨_,_,e,List.Subset.refl _⟩
    rcases List.mem_append.mp e with b|b
    · obtain ⟨g,t,u,v⟩ := ih b
      exact ⟨g,t,u,fun _ a => List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl (v a))))⟩
    · obtain ⟨g,t,u,v⟩ := jh b
      exact ⟨g,t,u,fun _ a => List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr (v a))))⟩

theorem nextWindow {f : Tree k p} {r w : Word} (h : w ∈ windows f r) (m : modal w) :
    ∃ (c : Vector Bool k) (g : Tree k p) (t : Word),
      w = putTree (.next c g) t ∧ windows g t ⊆ windows f r := by
  obtain ⟨g,t,rfl,s⟩ := inside h
  cases g <;> try solve | simp [modal,tagAt,putTree] at m
  exact ⟨_,_,_,rfl,fun _ a => s (List.mem_cons.mpr (.inr a))⟩

end ATL.Complexity.FlatSAT
