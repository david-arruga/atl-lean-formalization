import ATL.Encoding.ArrivalTicketControl

/-! Exact local times for copying the frame and advancing its tag.
Returning the untouched high digits costs time even without a carry. -/
namespace ATL.Encoding.Listed.Forward.Ticket
open Wire.Pull.Header MenuControl

theorem measure (r o c : Word) (n i : Nat) :
    Local.run prog (n+1) (st .header (putHeader n r) o c [] i) =
      st .payload r (push (putHeader n []) o) c [] (i+n) := by
  induction n generalizing o i with
  | zero => rfl
  | succ n ih =>
    rw [putHeader,Local.run]
    change Local.run prog (n+1) (st .header (putHeader n r) (true::o) c [] (i+1)) = _
    rw [ih,putHeader]
    simp [push,List.append_assoc,Nat.succ_add]
    rfl

theorem copy (r o c p : Word) :
    Local.run prog (p.length+1) (st .payload (p++r) o c [] p.length) =
      st .write r (push p o) c [] 0 := by
  induction p generalizing o with
  | nil => rfl
  | cons b p ih =>
    rw [List.length_cons,Local.run]
    change Local.run prog (p.length+1) (st .payload (p++r) (b::o) c [] p.length) = _
    rw [ih]
    simp [push,List.append_assoc]

theorem write (r o c d : Word) :
    Local.run prog (c.length+1) (st .write r o c d 0) =
      st .carry r (push c o) [] (push c d) 0 := by
  induction c generalizing o d with
  | nil => rfl
  | cons b c ih =>
    rw [List.length_cons,Local.run]
    change Local.run prog (c.length+1) (st .write r (b::o) c (b::d) 0) = _
    rw [ih]
    simp [push,List.append_assoc]

theorem restore (r o c d : Word) :
    Local.run prog (d.length+1) (st .restore r o c d 0) =
      st .header r o (push d c) [] 0 := by
  induction d generalizing c with
  | nil => rfl
  | cons b d ih =>
    rw [List.length_cons,Local.run]
    change Local.run prog (d.length+1) (st .restore r o (b::c) d 0) = _
    rw [ih]
    simp [push,List.append_assoc]

theorem carry (r o c d : Word) :
    Local.run prog (d.length+1) (st .carry r o c d 0) =
      st .header r o (push (inc d).1 c) [] 0 := by
  induction d generalizing c with
  | nil => rfl
  | cons b d ih =>
    rw [List.length_cons,Local.run]
    cases b
    · change Local.run prog (d.length+1) (st .restore r o (true::c) d 0) = _
      rw [restore]
      simp [push,inc,List.append_assoc]
    · change Local.run prog (d.length+1) (st .carry r o (false::c) d 0) = _
      rw [ih]
      simp [push,inc,List.append_assoc]

end ATL.Encoding.Listed.Forward.Ticket
