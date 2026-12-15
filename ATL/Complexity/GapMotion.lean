import ATL.Complexity.GapControl

/-! A single move crosses the interval at most once. Charges include
the stationary tick that returns control to the simulated state. -/
namespace ATL.Complexity.GapMotion
open DecisionLink TickPath GapTape GapControl

variable {a h n : Nat} (M : Machine n a) (g : Gap h) (p : Fin n) (s : Tape a)

theorem forward (d : Nat) (le : d ≤ g.width) :
    Path (sim M h) ⟨seek p .right,g.cut+g.width-d,expand g s⟩ d
      ⟨seek p .right,g.cut+g.width,expand g s⟩ := by
  induction d with
  | zero => simp; exact .refl _
  | succ d ih =>
    have x := travel M g p s .right (by decide) (g.cut+g.width-((d+1 : Nat) : Int))
      (by omega) (by omega)
    rw [Motion.offset,show g.cut+g.width-((d+1 : Nat) : Int)+1 = g.cut+g.width-d by omega] at x
    have y := join x (ih (by omega))
    rw [Nat.add_comm 1 d] at y
    exact y

theorem backward (d : Nat) (le : d ≤ g.width) :
    Path (sim M h) ⟨seek p .left,g.cut-1+d,expand g s⟩ d
      ⟨seek p .left,g.cut-1,expand g s⟩ := by
  induction d with
  | zero => simp; exact .refl _
  | succ d ih =>
    have x := travel M g p s .left (by decide) (g.cut-1+((d+1 : Nat) : Int))
      (by omega) (by omega)
    rw [Motion.offset,show g.cut-1+((d+1 : Nat) : Int)+ -1 = g.cut-1+d by omega] at x
    have y := join x (ih (by omega))
    rw [Nat.add_comm 1 d] at y
    exact y

theorem move (i : Int) (m : Motion) :
    ∃ t ≤ g.width+1, Path (sim M h) ⟨seek p m,addr g i+m.offset,expand g s⟩ t
      ⟨base p,addr g (i+m.offset),expand g s⟩ := by
  have a := arrive M g p s m (i+m.offset)
  by_cases e : addr g i+m.offset = addr g (i+m.offset)
  · rw [e]; exact ⟨1,by omega,a⟩
  refine ⟨_,Nat.le_refl _,join ?_ a⟩
  cases m <;> simp only [Motion.offset] at e ⊢
  · have c : i = g.cut := by
      unfold addr at e
      split at e <;> split at e <;> omega
    subst i
    rw [addr,addr,if_neg (by omega),if_pos (by omega),
      show g.cut+g.width+ -1 = g.cut-1+g.width by omega,show g.cut+ -1 = g.cut-1 by omega]
    exact backward M g p s _ (Nat.le_refl _)
  · simp at e
  · have c : i+1 = g.cut := by
      unfold addr at e
      split at e <;> split at e <;> omega
    rw [addr,addr,if_pos (by omega),if_neg (by omega),c]
    simpa only [Int.add_sub_cancel] using forward M g p s _ (Nat.le_refl _)

end ATL.Complexity.GapMotion
