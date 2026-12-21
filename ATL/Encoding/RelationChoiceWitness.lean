import ATL.Encoding.RelationChoiceHard

/-! Without distinguishable branch tags, ordinary forward simulation
can match both branches of a universal vertex by its safe successor. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.Witness
open Vertex

abbrev Options (_ : Bool) := Bool

def exampleArena (all : Bool) : Arena Bool Options where
  step _ i := i
  all _ := all
  bad s := s
  choose _ := false
  mark _ i j := i == j
  exactMark _ _ _ := by simp

theorem existential (back : Bool) : related (exampleArena false) back false := by
  rw [reflects]
  refine ⟨fun s => s = false,?_,rfl⟩
  rintro s rfl
  exact ⟨rfl,false,rfl⟩

theorem universal (back : Bool) : ¬ related (exampleArena true) back false := by
  rw [reflects]
  rintro ⟨P,h,g⟩
  have a : ∀ i : Bool, P i := (h false g).2
  have b : true = false := (h true (a true)).1
  contradiction

inductive Weak : Rel Options where
  | start (x : Bool) : Weak (base x false) (base false true)
  | branch (x i : Bool) : Weak (pin x i false) (pin false false true)

theorem erased :
    ∃ R : Rel Options, R (base false false) (base false true) ∧
      ∀ x y, R x y →
        (label (exampleArena true) x).1 = (label (exampleArena true) y).1 ∧
        matchesStep (exampleArena true) R x y := by
  refine ⟨Weak,.start _,?_⟩
  intro x y g
  cases g with
  | start x =>
    refine ⟨rfl,?_⟩
    intro u hu
    change ∃ i, u = pin x i false at hu
    obtain ⟨i,rfl⟩ := hu
    exact ⟨pin false false true,⟨false,rfl⟩,.branch _ _⟩
  | branch x i =>
    refine ⟨rfl,?_⟩
    rintro u rfl
    exact ⟨base false true,rfl,.start _⟩

end ATL.Encoding.Listed.Relation.ChoiceGraph.Witness
