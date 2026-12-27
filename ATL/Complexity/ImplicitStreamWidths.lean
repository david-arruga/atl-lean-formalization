import ATL.Complexity.ImplicitStreamCall

/-! Restore fixed widths at both column boundaries. -/
namespace ATL.Complexity.Implicit.Stream
open Encoding ATSStack
open ATSPromise.Syntax (Q K pos)
open ATSPrintIndex (unary)

variable (m : Phase)
local notation "walk" => Program.Path (table m)

theorem destEat (last : Bool) (u w : Word) (n r p k a b t : Nat) :
    walk (atPos (.dest last) (u ++ w) n r p k a b u.length t) (u.length+1)
      (atPos (.saveDest last) w n r p k a b 0 (t+u.length)) := by
  induction u generalizing t with
  | nil => exact .step rfl
  | cons x u ih =>
    have h : walk (atPos (.dest last) ((x::u) ++ w) n r p k a b (x::u).length t) 1
        (atPos (.dest last) (u ++ w) n r p k a b u.length (t+1)) := by
      exact .step (congrArg (State.mk _) (by funext i; cases i with | body j => cases j <;> rfl | _ => rfl))
    rw [List.length_cons,show t+(u.length+1) = t+1+u.length by omega]
    exact (h.trans (ih _)).mono (by omega)

theorem destRestore (last : Bool) (w : Word) (n r p k a b z t : Nat) :
    walk (atPos (.saveDest last) w n r p k a b z t) (t+1)
      (atPos (if last then .rows else .rules) w n r p k a b (z+t) 0) := by
  induction t generalizing z with
  | zero => exact .step rfl
  | succ t ih =>
    have h : walk (atPos (.saveDest last) w n r p k a b z (t+1)) 1
        (atPos (.saveDest last) w n r p k a b (z+1) t) := by
      exact .step (congrArg (State.mk _) (by funext i; cases i with | body j => cases j <;> rfl | _ => rfl))
    rw [show z+t.succ = z+1+t by omega]
    exact (h.trans (ih _)).mono (by omega)

theorem dest (last : Bool) (u w : Word) (n r p k a b z : Nat) (e : u.length = z) :
    walk (atPos (.dest last) (u ++ w) n r p k a b z 0) (2*z+2)
      (atPos (if last then .rows else .rules) w n r p k a b z 0) := by
  subst z
  have x := destEat m last u w n r p k a b 0
  have y := destRestore m last w n r p k a b 0 u.length
  rw [Nat.zero_add] at x y
  exact (x.trans y).mono (by omega)

theorem labelsEat (u w : Word) (n r l k a b t : Nat) :
    walk (atPos .labels (u ++ w) n r u.length k a b l t) (u.length+1)
      (atPos .saveLabels w n r 0 k a b l (t+u.length)) := by
  induction u generalizing t with
  | nil => exact .step rfl
  | cons x u ih =>
    have h : walk (atPos .labels ((x::u) ++ w) n r (x::u).length k a b l t) 1
        (atPos .labels (u ++ w) n r u.length k a b l (t+1)) := by
      exact .step (congrArg (State.mk _) (by funext i; cases i with | body j => cases j <;> rfl | _ => rfl))
    rw [List.length_cons,show t+(u.length+1) = t+1+u.length by omega]
    exact (h.trans (ih _)).mono (by omega)

theorem labelsRestore (w : Word) (n r l k a b z t : Nat) :
    walk (atPos .saveLabels w n r z k a b l t) (t+1)
      (atPos .menus w n r (z+t) k a b l 0) := by
  induction t generalizing z with
  | zero => exact .step rfl
  | succ t ih =>
    have h : walk (atPos .saveLabels w n r z k a b l (t+1)) 1
        (atPos .saveLabels w n r (z+1) k a b l t) := by
      exact .step (congrArg (State.mk _) (by funext i; cases i with | body j => cases j <;> rfl | _ => rfl))
    rw [show z+t.succ = z+1+t by omega]
    exact (h.trans (ih _)).mono (by omega)

theorem labels (u w : Word) (n r l k a b z : Nat) (e : u.length = z) :
    walk (atPos .labels (u ++ w) n r z k a b l 0) (2*z+2)
      (atPos .menus w n r z k a b l 0) := by
  subst z
  have x := labelsEat m u w n r l k a b 0
  have y := labelsRestore m w n r l k a b 0 u.length
  rw [Nat.zero_add] at x y
  exact (x.trans y).mono (by omega)

end ATL.Complexity.Implicit.Stream
