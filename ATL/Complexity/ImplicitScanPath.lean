import ATL.Complexity.ImplicitScan

/-! Charge the fixed address twice and the terminated action once. -/
namespace ATL.Complexity.Implicit.Reader
open Encoding Guarded ATSStack

set_option maxHeartbeats 600000


open ATSPromise.Syntax (K Q pos)
open ATSPrintIndex (unary)

def atWidth (q : Q) (w : Word) (n s l t : Nat) := pos q w n s 0 l t

theorem eat (u w : Word) (n s t : Nat) :
    scanner.Path (atWidth (.eat false) (u ++ w) n s u.length t) (u.length+1)
      (atWidth (.restore false) w n s 0 (t+u.length)) := by
  induction u generalizing t with
  | nil => exact .step rfl
  | cons a u ih =>
    have h : scanner.Path (atWidth (.eat false) ((a::u) ++ w) n s (a::u).length t)
        1 (atWidth (.eat false) (u ++ w) n s u.length (t+1)) := by
      exact .step (congrArg (State.mk _) (by funext i; cases i <;> rfl))
    rw [List.length_cons,show t+(u.length+1) = t+1+u.length by omega]
    exact (h.trans (ih _)).mono (by omega)

theorem restore (w : Word) (n s l t : Nat) :
    scanner.Path (atWidth (.restore false) w n s l t) (t+1)
      (atWidth (.eat true) w n s (l+t) 0) := by
  induction t generalizing l with
  | zero => exact .step rfl
  | succ t ih =>
    have h : scanner.Path (atWidth (.restore false) w n s l (t+1))
        1 (atWidth (.restore false) w n s (l+1) t) := by
      exact .step (congrArg (State.mk _) (by funext i; cases i <;> rfl))
    rw [show l+t.succ = l+1+t by omega]
    exact (h.trans (ih _)).mono (by omega)

theorem action (v : Nat) (w : Word) (n s z : Nat) :
    scanner.Path (atWidth (.eat true) (putHeader v w) n s z 0) (v+1)
      (atWidth .start w n s z 0) := by
  induction v with
  | zero => exact .step (congrArg (State.mk _) (by funext i; cases i <;> rfl))
  | succ v ih =>
    have h : scanner.Path (atWidth (.eat true) (putHeader (v+1) w) n s z 0) 1
        (atWidth (.eat true) (putHeader v w) n s z 0) :=
      .step (congrArg (State.mk _) (by funext i; cases i <;> rfl))
    exact (h.trans ih).mono (by omega)

theorem tag (a b c : Bool) (w : Word) (n s k z d : Nat) (q : Q)
    (e : (third a b c).1 = q) (g : (third a b c).2.act (unary (s+1)) = unary (s+d)) :
    scanner.Path (pos .start (a::b::c::w) (n+1) (s+1) k z 0) 3
      (pos q w n (s+d) k z 0) := by
  have f : scanner.Path (pos .start (a::b::c::w) (n+1) (s+1) k z 0)
      1 (pos (.first a) (b::c::w) n (s+1) k z 0) :=
    .step (congrArg (State.mk _) (by funext i; cases i <;> rfl))
  have h : scanner.Path (pos (.first a) (b::c::w) n (s+1) k z 0)
      1 (pos (.second a b) (c::w) n (s+1) k z 0) :=
    .step (congrArg (State.mk _) (by funext i; cases i <;> rfl))
  have u : scanner.Path (pos (.second a b) (c::w) n (s+1) k z 0)
      1 (pos q w n (s+d) k z 0) := by
    subst q
    apply Program.Path.step
    exact congrArg (State.mk _) (by funext i; cases i <;> first | rfl | exact g)
  exact (f.trans h).trans u

end ATL.Complexity.Implicit.Reader
