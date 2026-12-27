import ATL.Complexity.ImplicitStream

/-! Lift one successful guard traversal and retain the unused budget. -/
namespace ATL.Complexity.Implicit.Stream
open Encoding ATSStack
open ATSPromise.Syntax (Q K pos)
open ATSPrintIndex (unary)

variable (m : Phase)
local notation "walk" => Program.Path (table m)

theorem call (r p k a z t : Nat) (x : State Q K Bool) :
    walk (liftState r p k a z x) t (liftState r p k a z (Reader.scanner.runFrom x t)) := by
  induction t generalizing x with
  | zero => exact .refl _
  | succ t ih =>
    rw [Program.runFrom_step]
    cases e : Reader.scanner.answer x.control with
    | some b =>
      have eq : Reader.scanner.tick x = x := by rw [Program.tick,e]
      rw [eq]
      exact (ih x).mono (by omega)
    | none =>
      have h : walk (liftState r p k a z x) 1
          (liftState r p k a z (Reader.scanner.tick x)) := by
        apply Program.Path.step
        simp only [liftState,Program.tick,table,e,Option.isSome_none,
          Bool.false_eq_true,↓reduceIte,tops]
        exact congrArg (State.mk _) (by funext i; cases i <;> rfl)
      exact (h.trans (ih _)).mono (by omega)

theorem one {k : Nat} (g : Guarded.Guard k) (w : Word) (n r p a z : Nat) :
    walk (atPos .rules (Wire.put g w) (n+g.size) r p k (a+1) (indexWidth k) z 0)
      (2*(Wire.put g w).length-2*w.length+3)
      (atPos (.dest false) w n r p k a (indexWidth k) z 0) := by
  have b : walk (atPos .rules (Wire.put g w) (n+g.size) r p k (a+1) (indexWidth k) z 0)
      1 (liftState r p k a z (Reader.entry k (n+g.size) 1 (Wire.put g w))) := by
    exact .step (congrArg (State.mk _) (by funext i; cases i with | body j => cases j <;> rfl | _ => rfl))
  have stop : Reader.scanner.Path (Reader.entry k n 0 w) 1
      (pos .done w n 0 0 (indexWidth k) 0) := by
    cases n <;> exact .step rfl
  obtain ⟨i,l,e⟩ := (Reader.guardPath g w n 0).trans stop
  have c := call m r p k a z i (Reader.entry k (n+g.size) 1 (Wire.put g w))
  rw [e] at c
  have d : walk (liftState r p k a z (pos .done w n 0 0 (indexWidth k) 0)) 1
      (atPos (.dest false) w n r p k a (indexWidth k) z 0) := by
    exact .step (congrArg (State.mk _) (by funext i; cases i with | body j => cases j <;> rfl | _ => rfl))
  exact ((b.trans c).trans d).mono (by omega)

end ATL.Complexity.Implicit.Stream
