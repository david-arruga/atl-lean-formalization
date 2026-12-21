import ATL.Encoding.ArrivalFeedControl

/-! Read the label field straight to the output, restore its mask and
seed the destination count with the original identifier width. -/
namespace ATL.Encoding.Listed.Forward.Feed
open MenuControl
variable (i r s c w o : Word) (n p k d b m : Nat)

theorem labels (l : Word) :
    run (l.length+1) (st .labels (l++i) r s c w o n l.length k d b 0 0 0) =
      st .mask i r s c w (push l o) n 0 k d (b+l.length) 0 0 0 := by
  induction l generalizing o b with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons,List.cons_append,run]
    change run (l.length+1) (st .labels (l++i) r s c w (x::o) n l.length k d (b+1) 0 0 0) = _
    rw [ih]
    simp [push,List.append_assoc,show b+1+l.length = b+(l.length+1) by omega]

theorem mask :
    run (b+1) (st .mask i r s c w o n p k d b 0 0 0) =
      st .width i r s c w o n (p+b) k d 0 0 0 0 := by
  induction b generalizing p with
  | zero => rfl
  | succ b ih =>
    rw [show p+b.succ = p+1+b by omega]
    exact ih (p+1)

theorem width :
    run (d+1) (st .width i r s c w o n p k d b m 0 0) =
      st .restore i r s c w o n p k 0 (b+d) (m+d) 0 0 := by
  induction d generalizing b m with
  | zero => rfl
  | succ d ih =>
    rw [show b+d.succ = b+1+d by omega,show m+d.succ = m+1+d by omega]
    exact ih (b+1) (m+1)

theorem restore :
    run (b+1) (st .restore i r s c w o n p k d b m 0 0) =
      st .player i r s c w o n p k (d+b) 0 m 0 0 := by
  induction b generalizing d with
  | zero => rfl
  | succ b ih =>
    rw [show d+b.succ = d+1+b by omega]
    exact ih (d+1)

def headerTime (p d : Nat) := (p+1)+((p+1)+((d+1)+(d+1)))

theorem begin_row (l : Word) :
    run (headerTime l.length d) (st .labels (l++i) r s c w o n l.length k d 0 0 0 0) =
      st .player i r s c w (push l o) n l.length k d 0 d 0 0 := by
  rw [headerTime,add,labels,Nat.zero_add,add,mask,Nat.zero_add,add,width,Nat.zero_add,restore,
    Nat.zero_add]

end ATL.Encoding.Listed.Forward.Feed
