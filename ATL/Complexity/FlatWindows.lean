import ATL.Complexity.FlatEvery

/-! A node is uniquely addressed by its remaining bit count inside a fixed tree. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {k p : Nat}
open ATSPromise.Syntax

def windows : Tree k p → Word → List Word
  | .atom a, r => [putTree (.atom a : Tree k p) r]
  | .neg f, r => putTree (.neg f) r :: windows f r
  | .disj f g, r => putTree (.disj f g) r :: (windows f (putTree g r) ++ windows g r)
  | .next c f, r => putTree (.next c f) r :: windows f r
  | .always c f, r => putTree (.always c f) r :: windows f r
  | .until c f g, r => putTree (.until c f g) r :: (windows f (putTree g r) ++ windows g r)

theorem atRoot (f : Tree k p) (r : Word) : putTree f r ∈ windows f r := by
  cases f <;> simp [windows]

theorem visit_iff (P : Word → Prop) (f : Tree k p) (r : Word) :
    visit P f r ↔ ∀ u ∈ windows f r, P u := by
  induction f generalizing r <;> simp [visit,windows, or_imp, forall_and, *]

theorem allWindows (P : Word → Prop) (f : Tree k p) (r : Word) :
    every k p (putTree f r) P ↔ ∀ u ∈ windows f r, P u := by
  rw [every_eq,visit_iff]

theorem suffixOf {f : Tree k p} {r w : Word} (h : w ∈ windows f r) :
    ∃ a, putTree f r = a ++ w := by
  induction f generalizing r with
  | atom i => simp [windows] at h; exact ⟨[],h.symm⟩
  | neg f ih =>
    rcases List.mem_cons.mp h with rfl|u
    · exact ⟨[],rfl⟩
    obtain ⟨a,e⟩ := ih u
    exact ⟨[false,false,true] ++ a,by simp [putTree,e]⟩
  | next c f ih | always c f ih =>
    rcases List.mem_cons.mp h with rfl|u
    · exact ⟨[],rfl⟩
    obtain ⟨a,e⟩ := ih u
    simp only [putTree,e,← List.append_assoc]; exact ⟨_ :: _ :: _ :: _,rfl⟩
  | disj f g ih jh | «until» _ f g ih jh =>
    rcases List.mem_cons.mp h with rfl|u
    · exact ⟨[],rfl⟩
    have d : ∃ a, putTree f (putTree g r) = a ++ w := by
      rcases List.mem_append.mp u with v|v
      · exact ih v
      obtain ⟨a,e⟩ := jh v
      exact ⟨putTree f a,by rw [e,putTree_append]⟩
    obtain ⟨a,e⟩ := d
    simp only [putTree,e,← List.append_assoc]; exact ⟨_ :: _ :: _ :: _,rfl⟩

theorem suffix_eq {f : Tree k p} {r w : Word} (h : w ∈ windows f r) :
    (putTree f r).drop ((putTree f r).length-w.length) = w := by
  obtain ⟨a,e⟩ := suffixOf h
  rw [e,List.length_append,Nat.add_sub_cancel,List.drop_left]

end ATL.Complexity.FlatSAT
