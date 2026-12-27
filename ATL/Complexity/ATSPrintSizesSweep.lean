import ATL.Complexity.ATSPrintSizes

/-! The inner loop traverses the clause track once in each direction.
All eight output cells are pushed by individual transitions. -/
namespace ATL.Complexity.ATSPrintSizes
open ATSStack
variable (seq : Bool) (j r : Nat)

theorem eight (a b c : Nat) :
    (program seq).Path (ready .inner j (a+1) b r c) 8
      (ready .inner j a (b+1) r (c+8)) := by
  refine ⟨8,Nat.le_refl _,?_⟩
  apply congrArg (State.mk Control.inner)
  funext t
  cases t <;> rfl

theorem forward (a b c : Nat) :
    (program seq).Path (ready .inner j a b r c) (8*a+1)
      (ready .back j 0 (b+a) r (c+8*a)) := by
  induction a generalizing b c with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero]
    apply Program.Path.step
    rfl
  | succ a ih =>
    have h := (eight seq j r a b c).trans (ih (b+1) (c+8))
    rw [show b+1+a = b+(a+1) by omega,show c+8+8*a = c+8*(a+1) by omega] at h
    exact h.mono (by omega)

theorem restore (a b c : Nat) :
    (program seq).Path (ready .back j a b r c) (b+1)
      (ready .outer j (a+b) 0 r c) := by
  induction b generalizing a with
  | zero =>
    apply Program.Path.step
    rfl
  | succ b ih =>
    have e : (program seq).Path (ready .back j a (b+1) r c) 1
        (ready .back j (a+1) b r c) := by
      apply Program.Path.step
      apply congrArg (State.mk Control.back)
      funext t
      cases t <;> rfl
    have h := e.trans (ih (a+1))
    rw [show a+1+b = a+(b+1) by omega] at h
    exact h.mono (by omega)

theorem sweep (n c : Nat) :
    (program seq).Path (ready .inner j n 0 r c) (9*n+2)
      (ready .outer j n 0 r (c+8*n)) := by
  have h := forward seq j r n 0 c
  rw [Nat.zero_add] at h
  have g := h.trans (restore seq j r 0 n _)
  rw [Nat.zero_add] at g
  exact g.mono (by omega)

end ATL.Complexity.ATSPrintSizes
