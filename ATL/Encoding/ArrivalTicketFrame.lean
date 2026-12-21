import ATL.Encoding.ArrivalTicketPass

/-! Framing one record and restoring the direction of the output. -/
namespace ATL.Encoding.Listed.Forward.Ticket
open MenuControl Wire.Pull.Header

def price (p : Word) (w : Nat) := (p.length+1) + (p.length+1 + (w+1 + (w+1)))

theorem record (r o c p : Word) :
    Local.run prog (price p c.length) (st .header (Layer.chunk p ++ r) o c [] 0) =
      st .header r (push (Tape.frame (p,c)) o) (advanceBits c) [] 0 := by
  rw [price,Layer.chunk,← putHeader_append,Local.add,measure,Nat.zero_add,Local.add,
    copy,Local.add,write]
  have len : (push c []).length = c.length := by simp [push]
  have h := carry r (push c (push p (push (putHeader p.length []) o))) [] (push c [])
  rw [len] at h
  rw [h]
  simp [Tape.frame,push,advanceBits,List.append_assoc]

theorem turn (r o c : Word) :
    Local.run prog o.length (st .turn r o c [] 0) =
      st .turn (push o r) [] c [] 0 := by
  induction o generalizing r with
  | nil => rfl
  | cons b o ih =>
    rw [List.length_cons,Local.run]
    change Local.run prog o.length (st .turn (b::r) o c [] 0) = _
    rw [ih]
    simp [push,List.append_assoc]

end ATL.Encoding.Listed.Forward.Ticket
