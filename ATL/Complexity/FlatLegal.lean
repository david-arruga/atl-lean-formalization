import ATL.Complexity.FlatBounded

/-! On any legal path the grand coalition can replay its joint actions using the length of the history. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}
variable (M : Model (Fin n) S (Fin p)) (s : S)
open Game (past)

def legal (v : Nat → S) := v 0 = s ∧ ∀ i, ∃ j, M.next (v i) j = v (i+1)

theorem legal_of {C : Fin n → Prop} {F : M.toGame.Strategy C} {v : Nat → S}
    (h : M.Outcome C s F v) : legal M s v :=
  ⟨h.1,fun i => by obtain ⟨j,_,e⟩ := h.2 i; exact ⟨j,e⟩⟩

theorem replay {C : Fin n → Prop} {W : (Nat → S) → Prop} (d : ∀ i, C i)
    {v : Nat → S} (l : legal M s v) (a : W v) : M.Enforces C s W := by
  classical
  let act := fun i (b : S) => if h : ∃ j, M.next b j = v (i+1) then h.choose
    else fun t => Classical.choice (M.actionNonempty b t)
  refine ⟨fun xs b t _ => act xs.length b t,fun u o => ?_⟩
  have eq (i : Nat) : u i = v i := by
    induction i with
    | zero => exact o.1.trans l.1.symm
    | succ i ih =>
      obtain ⟨j,c,e⟩ := o.2 i
      have g : j = act (past u i).length (u i) := funext fun t => c t (d t)
      rw [← e,g,Game.past_length,ih]
      unfold act
      rw [dif_pos (l.2 i)]
      exact (l.2 i).choose_spec
  rwa [funext eq]

end ATL.Complexity.FlatSAT.Temporal
