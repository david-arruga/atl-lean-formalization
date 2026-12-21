import ATL.Encoding.ArrivalGaugeLoop

/-! Returning the spent unary marks preserves the argument. A sole
zero bit for a singleton domain must contribute one width mark. -/
namespace ATL.Encoding.Listed.Forward.Gauge
open Stack Wire.Pull.Header

def zeros (j : Job) (n : Nat) :=
  if j == .target then List.replicate n false else []

theorem restore (j : Job) (f : Bank Word) (n s : Nat) (a : Word) :
    Local.run (prog j) s (st f .restore n s a [] 0 []) =
      st f .restore (n+s) 0 a [] 0 [] := by
  induction s generalizing n with
  | zero => rfl
  | succ s ih =>
    rw [show n+s.succ = n+1+s by omega]
    exact ih (n+1)

theorem return_marks (j : Job) (f : Bank Word) (n : Nat) (a : Word) :
    Local.run (prog j) (1+n) (ready f 0 n a) = st f .restore n 0 a [] 0 [] := by
  rw [Local.add]
  have g := restore j f 0 n a
  rw [Nat.zero_add] at g
  exact g

theorem emit (j : Job) (f : Bank Word) (n : Nat) (a : Word) (d : Nat) :
    Local.run (prog j) a.length (st f .emit n 0 a [] d (zeros j d)) =
      st f .emit n 0 [] [] (d+a.length) (zeros j (d+a.length)) := by
  induction a generalizing d with
  | nil => rfl
  | cons x a ih =>
    rw [List.length_cons,Local.run,show d+(a.length+1) = d+1+a.length by omega]
    have g : Local.step (prog j) (st f .emit n 0 (x::a) [] d (zeros j d)) =
        st f .emit n 0 a [] (d+1) (zeros j (d+1)) := by
      cases j <;> rfl
    rw [g,ih]

theorem width_out (j : Job) (f : Bank Word) (n : Nat) (a : Word) (h : j ≠ .address) :
    Local.run (prog j) (a.length+2) (st f .restore n 0 a [] 0 []) =
      st f .emit n 0 [] [] (max 1 a.length) (zeros j (max 1 a.length)) := by
  cases a with
  | nil => cases j <;> first | rfl | contradiction
  | cons x a =>
    have g := emit j f n (x::a) 0
    rw [Nat.zero_add] at g
    rw [show max 1 (x::a).length = (x::a).length by simp]
    cases j <;> first | exact g | contradiction

end ATL.Encoding.Listed.Forward.Gauge
