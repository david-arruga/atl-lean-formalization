import ATL.Encoding.ArrivalGaugeControl

/-! Exact costs of the outward and return passes, including propagation
through every trailing one and a possible new leading bit. -/
namespace ATL.Encoding.Listed.Forward.Gauge
open MenuControl Wire.Pull.Header Stack
variable (j : Job) (f : Bank Word) (n s : Nat) (a b : Word)

theorem reverse :
    Local.run (prog j) (a.length+1) (st f .reverse n s a b 0 []) =
      st f .carry n s [] (push a b) 0 [] := by
  induction a generalizing b with
  | nil => rfl
  | cons x a ih =>
    rw [List.length_cons,Local.run]
    change Local.run (prog j) (a.length+1) (st f .reverse n s a (x::b) 0 []) = _
    rw [ih]
    simp [push,List.append_assoc]

theorem back :
    Local.run (prog j) (b.length+1) (st f .back n s a b 0 []) =
      ready f n s (push b a) := by
  induction b generalizing a with
  | nil => rfl
  | cons x b ih =>
    rw [List.length_cons,Local.run]
    change Local.run (prog j) (b.length+1) (st f .back n s (x::a) b 0 []) = _
    rw [ih]
    simp [push,List.append_assoc]

theorem carry :
    Local.run (prog j) (b.length+1) (st f .carry n s a b 0 []) =
      ready f n s (push (inc b).1 a) := by
  induction b generalizing a with
  | nil => rfl
  | cons x b ih =>
    rw [List.length_cons,Local.run]
    cases x
    · change Local.run (prog j) (b.length+1) (st f .back n s (true::a) b 0 []) = _
      rw [back]
      simp [push,inc,List.append_assoc]
    · change Local.run (prog j) (b.length+1) (st f .carry n s (false::a) b 0 []) = _
      rw [ih]
      simp [push,inc,List.append_assoc]

theorem one :
    Local.run (prog j) (2*a.length+3) (ready f (n+1) s a) =
      ready f n (s+1) (Ticket.advanceBits a) := by
  rw [show 2*a.length+3 = (a.length+1+(a.length+1))+1 by omega,Local.run]
  change Local.run (prog j) _ (st f .reverse n (s+1) a [] 0 []) = _
  rw [Local.add,reverse,push,List.append_nil]
  have h := carry j f n (s+1) [] a.reverse
  simp [push] at h
  exact h

end ATL.Encoding.Listed.Forward.Gauge
