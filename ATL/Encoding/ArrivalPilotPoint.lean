import ATL.Encoding.ArrivalPilotFields

/-! Keep the point in reverse order while returning the original
width. One copy of the width will be needed throughout the scan. -/
namespace ATL.Encoding.Listed.Forward.Pilot
open MenuControl
variable (i o l : Word) (k p n d b a : Nat)

theorem point (w : Word) :
    Local.run prog (w.length+1) (st .point (w++i) l o k p n w.length b a) =
      st .restore i (push w l) o k p n 0 (b+w.length) (a+w.length) := by
  induction w generalizing l b a with
  | nil => rfl
  | cons x w ih =>
    rw [List.length_cons,List.cons_append,Local.run]
    change Local.run prog (w.length+1)
      (st .point (w++i) (x::l) o k p n w.length (b+1) (a+1)) = _
    rw [ih]
    simp [push,List.append_assoc,show b+1+w.length = b+(w.length+1) by omega,
      show a+1+w.length = a+(w.length+1) by omega]

theorem restore :
    Local.run prog b (st .restore i l o k p n d b a) =
      st .restore i l o k p n (d+b) 0 a := by
  induction b generalizing d with
  | zero => rfl
  | succ b ih =>
    rw [show d+b.succ = d+1+b by omega]
    exact ih (d+1)

def pair (k p : Nat) := putHeader k [] ++ putHeader p []

def price (k p q : Nat) := ((k+1)+((p+1)+((q+1)+
  ((Gauge.widthTime q+1)+((indexWidth q+1)+indexWidth q)))))+1

theorem before (w : Word) (h : 0 < n) (len : w.length = indexWidth n) :
    Local.run prog (price k p n - 1)
      (boot (putHeader k (putHeader p (putHeader n (w++i))))) =
      st .restore i (push w []) (push (pair k p) []) k p n (indexWidth n) 0 (indexWidth n) := by
  have g := point i (push (pair k p) []) [] k p n 0 0 w
  rw [len,Nat.zero_add,pair] at g
  rw [pair,price,Nat.add_sub_cancel,boot,Local.add,players,Nat.zero_add,
    Local.add,atoms,Nat.zero_add,← push_append,Local.add,states,Nat.zero_add,
    Local.add,width _ _ _ _ _ h,Local.add,g,restore,Nat.zero_add]

end ATL.Encoding.Listed.Forward.Pilot
