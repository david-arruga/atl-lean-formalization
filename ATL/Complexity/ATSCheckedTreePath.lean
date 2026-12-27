import ATL.Complexity.ATSCheckedTreeScan

/-! Charges for tags and payloads include restoring the width
counters, independent of every preceding and following token. -/
namespace ATL.Complexity.ATSPromise.Syntax
open Encoding ATSStack
open ATSPrintIndex (unary)
set_option maxHeartbeats 600000

def field (m : Bool) (q : Q) (w : Word) (n s l other t : Nat) :=
  pos q w n s (if m then l else other) (if m then other else l) t

theorem eat (m : Bool) (u w : Word) (n s o t : Nat) :
    scanner.Path (field m (.eat m) (u ++ w) n s u.length o t) (u.length+1)
      (field m (.restore m) w n s 0 o (t+u.length)) := by
  induction u generalizing t with
  | nil => cases m <;> exact .step rfl
  | cons a u ih =>
    have h : scanner.Path (field m (.eat m) ((a::u) ++ w) n s (a::u).length o t)
        1 (field m (.eat m) (u ++ w) n s u.length o (t+1)) := by
      cases m <;> exact .step (congrArg (State.mk _) (by funext i; cases i <;> rfl))
    rw [List.length_cons,show t+(u.length+1) = t+1+u.length by omega]
    exact (h.trans (ih _)).mono (by omega)

theorem restore (m : Bool) (w : Word) (n s l o t : Nat) :
    scanner.Path (field m (.restore m) w n s l o t) (t+1)
      (field m .start w n s (l+t) o 0) := by
  induction t generalizing l with
  | zero => cases m <;> exact .step rfl
  | succ t ih =>
    have h : scanner.Path (field m (.restore m) w n s l o (t+1))
        1 (field m (.restore m) w n s (l+1) o t) := by
      cases m <;> exact .step (congrArg (State.mk _) (by funext i; cases i <;> rfl))
    rw [show l+t.succ = l+1+t by omega]
    exact (h.trans (ih _)).mono (by omega)

theorem skip (m : Bool) (u w : Word) (n s l o : Nat) (e : u.length = l) :
    scanner.Path (field m (.eat m) (u ++ w) n s l o 0) (2*l+2)
      (field m .start w n s l o 0) := by
  subst l
  have a := eat m u w n s o 0
  have b := restore m w n s 0 o u.length
  rw [Nat.zero_add] at a b
  exact (a.trans b).mono (by omega)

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

end ATL.Complexity.ATSPromise.Syntax
