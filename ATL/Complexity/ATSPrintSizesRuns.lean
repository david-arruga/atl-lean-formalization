import ATL.Complexity.ATSPrintSizesSweep

/-! Full paths from the three available unary dimensions, including
the empty level case. The bounded branch requires no round counter. -/
namespace ATL.Complexity.ATSPrintSizes
open ATSStack
variable (seq : Bool) (m n p : Nat)

theorem outer (j r c : Nat) :
    (program seq).Path (ready .outer j n 0 r c) ((9*n+4)*r+1)
      (ready .done (j+r) n 0 0 (c+(8*n+2)*r)) := by
  induction r generalizing j c with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    apply Program.Path.step
    rfl
  | succ r ih =>
    have e : (program seq).Path (ready .outer j n 0 (r+1) c) 2
        (ready .inner (j+1) n 0 r (c+2)) := by
      refine ⟨2,Nat.le_refl _,?_⟩
      apply congrArg (State.mk Control.inner)
      funext t
      cases t <;> rfl
    have g := (e.trans (sweep seq (j+1) r n _)).trans (ih _ _)
    rw [show j+1+r = j+(r+1) by omega,
      show c+2+8*n+(8*n+2)*r = c+(8*n+2)*(r+1) by rw [Nat.mul_succ]; omega] at g
    exact g.mono (by rw [Nat.mul_succ]; omega)

theorem sequential :
    (program true).Path (entry true m n p) ((9*n+4)*p+3)
      (finish true m n p) := by
  have e : (program true).Path (entry true m n p) 2 (ready .outer m n 0 p p) := by
    refine ⟨2,Nat.le_refl _,?_⟩
    apply congrArg (State.mk Control.outer)
    funext t
    cases t <;> rfl
  have h := e.trans (outer true n m p p)
  rw [show p+(8*n+2)*p = (8*n+3)*p by rw [Nat.succ_mul (8*n+2) p]; omega] at h
  exact h.mono (by omega)

theorem bounded :
    (program false).Path (entry false m n p) (9*n+5)
      (finish false m n p) := by
  have e : (program false).Path (entry false m n p) 2 (ready .inner m n 0 0 1) := by
    refine ⟨2,Nat.le_refl _,?_⟩
    apply congrArg (State.mk Control.inner)
    funext t
    cases t <;> rfl
  have h := (e.trans (sweep false m 0 n 1)).trans (outer false n m 0 _)
  simp only [Nat.mul_zero,Nat.add_zero,Nat.add_comm 1 (8*n)] at h
  exact h.mono (by omega)

theorem budget :
    (9*n+4)*(p+1)+3 ≤ 20*(m+n+p+2)^2 := by
  have h := Nat.mul_le_mul (show 9*n+4 ≤ 10*(m+n+p+2) by omega)
    (show p+1 ≤ m+n+p+2 by omega)
  rw [Nat.mul_assoc,← Nat.pow_two] at h
  have b : 0 < (m+n+p+2)^2 := Nat.pow_pos (by omega)
  omega

theorem runs :
    (program seq).Path (entry seq m n p) (20*(m+n+p+2)^2)
      (finish seq m n p) := by
  have h := budget m n p
  rw [Nat.mul_succ] at h
  cases seq
  · exact (bounded m n p).mono (by omega)
  · exact (sequential m n p).mono (by omega)

end ATL.Complexity.ATSPrintSizes
