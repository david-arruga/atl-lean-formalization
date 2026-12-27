import ATL.Complexity.ATSWitnessProgram

/-! The length pass simultaneously prepares a reversed copy of
the original question, its length marks, and the unary base for
the power subroutine. -/
namespace ATL.Complexity.ATSOracleTape.Witness
open Encoding ATSStack

abbrev Data := Stacks Raw.Track Bool
abbrev Extra := Stacks Aux Bool

def extra (z v : Word) (m : Nat) (n : Nat := 0)
    (tmp result src : Word := []) : Extra
  | .query => src
  | .rev => v
  | .marks => List.replicate m true
  | .cert => z
  | .count => List.replicate n true
  | .tmp => tmp
  | .result => result

def base (q : Word) (n : Nat) : Data
  | .word => q
  | .base => List.replicate n true
  | _ => []

def phase (k : Nat) (p : Phase) (s : Data) (a : Extra) : Node k :=
  ⟨.inl p,Sum.elim s a⟩

def loading (k : Nat) (q z u v : Word) (n : Nat) : Node k :=
  phase k .load (base q n) (extra z v n 0 [] [] u)

def core (k : Nat) (x : Raw.Frame (k-1)) (a : Extra) : Node k :=
  ⟨.inr x.control,Sum.elim x.stacks a⟩

theorem same {k : Nat} {x y : Node k} (h : x.control = y.control)
    (r : ∀ i, x.stacks (.inl i) = y.stacks (.inl i))
    (t : ∀ i, x.stacks (.inr i) = y.stacks (.inr i)) : x = y := by
  have e : x.stacks = y.stacks := by
    funext j
    cases j with
    | inl i => exact r i
    | inr i => exact t i
  cases x; cases y
  simp only [ATSStack.State.mk.injEq]
  exact ⟨h,e⟩

variable (k : Nat) (q z : Word)

theorem load (u v : Word) (n : Nat) :
    (program k).Path (loading k q z u v n) (u.length+1)
      (core k ⟨(Setup.one k).start,base q (n+u.length)⟩
        (extra z (u.reverse ++ v) (n+u.length))) := by
  induction u generalizing n v with
  | nil =>
    apply Program.Path.step
    apply same
    · rfl
    · intro i; rfl
    · intro i; cases i <;> rfl
  | cons b u ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show n+(u.length+1)=n+1+u.length by omega]
    refine ((Program.Path.step ?_).trans (ih (b::v) (n+1))).mono (by omega)
    apply same
    · rfl
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl

theorem loaded :
    (program k).Path (entry k q z) (q.length+1)
      (core k ((Setup.one k).initial q) (extra z q.reverse q.length)) := by
  have a : entry k q z = loading k q z q [] 0 := by
    apply same
    · rfl
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
  have b : (Setup.one k).initial q = ⟨(Setup.one k).start,base q q.length⟩ := by
    apply Raw.same
    · rfl
    intro i
    cases i <;> try rfl
    · exact List.map_id q
    · exact Setup.marks q
  have p := load k q z q [] 0
  rw [List.append_nil,Nat.zero_add,← b,← a] at p
  exact p

end ATL.Complexity.ATSOracleTape.Witness
