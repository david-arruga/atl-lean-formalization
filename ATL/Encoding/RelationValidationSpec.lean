import ATL.Encoding.RelationValidationRun
import ATL.Encoding.ListedProjectComparison

namespace ATL.Encoding.Listed.Relation.Validation
open Forward Forward.Physical Wire.Pull.Project

theorem noAnswer (K : Nat) (w : Word) (back : Bool) :
    permitted K w = none ↔ (limited K w back).1 = none := by
  constructor
  · intro h
    apply Option.eq_none_iff_forall_not_mem.mpr
    intro b e
    obtain ⟨z,g,hk,ok,_⟩ := (limited_iff ..).mp e
    have := (permitted_iff K w z).mpr ⟨g,hk,ok⟩
    rw [h] at this
    contradiction
  · intro h
    apply Option.eq_none_iff_forall_not_mem.mpr
    intro z e
    obtain ⟨g,hk,ok⟩ := (permitted_iff ..).mp e
    classical
    have := (limited_iff K w back (decide (Related z back ok))).mpr
      ⟨z,g,hk,ok,by simp⟩
    rw [h] at this
    contradiction

theorem reject_iff (K : Nat) (w : Word) (back : Bool) :
    finish K w = .reject ↔ (limited K w back).1 = none := by
  rw [← noAnswer,finish]
  cases permitted K w <;> simp [success]

theorem pass_iff (K : Nat) (w : Word) (l r m : Tape) :
    finish K w = .pass l r m ↔
      ∃ z, w = pair.bits z ∧ z.left.players.val ≤ K ∧ legal z ∧
        l = translated (source (lhs z)) ∧ r = translated (source (rhs z)) ∧
          m = place z.mask.toList.reverse := by
  constructor
  · unfold finish
    cases e : permitted K w with
    | none => intro h; contradiction
    | some z =>
      obtain ⟨a,b,c⟩ := (permitted_iff ..).mp e
      intro h
      cases h
      exact ⟨z,a,b,c,rfl,rfl,rfl⟩
  · rintro ⟨z,a,b,c,rfl,rfl,rfl⟩
    rw [finish,(permitted_iff K w z).mpr ⟨a,b,c⟩]
    rfl

def Cells (t : Tape) (w : Word) := ∀ i : Nat, t.cells ((i : Int)+1) = w[i]?

theorem cells (x : Source) :
    Cells (translated x) (Model.result x) ∧
      Bare.readGame (Model.result x) = some (Bare.projectGame x.target,[]) :=
  ⟨Model.outputCell _,(Bare.readGame_iff ..).mpr (List.append_nil _).symm⟩

/-- This stops at two explicit games and the original mask. Passing
validation is compatible with a negative answer in either mode. -/
theorem terminal (K : Nat) (w : Word) :
    ∃ t, t ≤ 2*K+61*w.length+17+768*w.length^(K+3) ∧
      stopped (run t (start K w)) ∧
      (∀ j, j < t → stopped (run j (start K w)) = false) ∧
      (∀ back, run t (start K w) = .reject ↔ (limited K w back).1 = none) ∧
      (∀ l r m, run t (start K w) = .pass l r m ↔
        ∃ z, w = pair.bits z ∧ z.left.players.val ≤ K ∧ legal z ∧
          l = translated (source (lhs z)) ∧ r = translated (source (rhs z)) ∧
            m = place z.mask.toList.reverse) := by
  obtain ⟨t,a,b,c⟩ := first K w
  rw [price_eq] at a
  refine ⟨t,a,?_,c,?_,?_⟩
  · rw [b,done]
  · rw [b]; exact reject_iff K w
  · rw [b]; exact pass_iff K w

end ATL.Encoding.Listed.Relation.Validation
