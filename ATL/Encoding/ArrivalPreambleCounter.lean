import ATL.Encoding.ArrivalPreamblePoint

/-! The identity register is emitted, incremented and finally erased.
The last increment need not fit the allotted field width. -/
namespace ATL.Encoding.Listed.Forward.Preamble
open MenuControl Wire.Pull.Header
variable (o a b : Word) (k d w : Nat)

def reg (q : PC) (k w : Nat) (o a b : Word) := st q [] [] o 0 0 k 0 w 0 a b

theorem zero :
    Local.run prog (d+1) (st .zero [] [] o 0 0 k d w 0 a []) =
      reg .next k w o (List.replicate d false ++ a) [] := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    rw [List.replicate_succ',List.append_assoc]
    exact ih (false::a)

theorem write :
    Local.run prog (a.length+1) (reg .write k w o a b) =
      reg .carry k w (push a o) [] (push a b) := by
  induction a generalizing b o with
  | nil => rfl
  | cons x a ih =>
    rw [List.length_cons,Local.run]
    change Local.run prog (a.length+1) (reg .write k w (x::o) a (x::b)) = _
    rw [ih]
    simp [push,List.append_assoc]

theorem back :
    Local.run prog (b.length+1) (reg .back k w o a b) =
      reg .next k w o (push b a) [] := by
  induction b generalizing a with
  | nil => rfl
  | cons x b ih =>
    rw [List.length_cons,Local.run]
    change Local.run prog (b.length+1) (reg .back k w o (x::a) b) = _
    rw [ih]
    simp [push,List.append_assoc]

theorem carry :
    Local.run prog (b.length+1) (reg .carry k w o a b) =
      reg .next k w o (push (inc b).1 a) [] := by
  induction b generalizing a with
  | nil => rfl
  | cons x b ih =>
    rw [List.length_cons,Local.run]
    cases x
    · change Local.run prog (b.length+1) (reg .back k w o (true::a) b) = _
      rw [back]
      simp [push,inc,List.append_assoc]
    · change Local.run prog (b.length+1) (reg .carry k w o (false::a) b) = _
      rw [ih]
      simp [push,inc,List.append_assoc]

theorem one :
    Local.run prog (2*a.length+3) (reg .next (k+1) w o a []) =
      reg .next k w (push a o) (Ticket.advanceBits a) [] := by
  rw [show 2*a.length+3 = (a.length+1+(a.length+1))+1 by omega,Local.run]
  change Local.run prog _ (reg .write k w o a []) = _
  rw [Local.add,write]
  have g := carry (push a o) [] (push a []) k w
  rw [show (push a []).length = a.length by simp [push]] at g
  rw [g]
  simp [push,Ticket.advanceBits]

end ATL.Encoding.Listed.Forward.Preamble
