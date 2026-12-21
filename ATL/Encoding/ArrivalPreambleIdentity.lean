import ATL.Encoding.ArrivalPreambleCounter

/-! All identity references in increasing original-state order.
The size of the final scratch register includes any exclusive carry. -/
namespace ATL.Encoding.Listed.Forward.Preamble
open MenuControl Wire.Pull.Header
variable {q : Nat}

theorem ordered (is : List (Fin q)) (b w : Nat) (o a : Word)
    (order : ∀ i (h : i < is.length), (is[i]'h).val = b+i)
    (rep : Ticket.Represents q b a) :
    Local.run prog (is.length*(2*indexWidth q+3)) (reg .next is.length w o a []) =
      reg .next 0 w (push (is.flatMap (Field.dest q).bits) o) (Gauge.iterate is.length a) [] := by
  induction is generalizing b o a with
  | nil => rw [List.length_nil,Nat.zero_mul]; rfl
  | cons j js ih =>
    have e : j.val = b := order 0 (by simp)
    have f : b < q := e ▸ j.isLt
    have d : a = (Field.dest q).bits j := by
      rw [Ticket.digits rep f,← e,Tags.field_eq j]
      rfl
    have g : ∀ i (h : i < js.length), (js[i]'h).val = b+1+i := by
      intro i h
      have z := order (i+1) (by simp [h])
      rw [List.getElem_cons_succ] at z
      omega
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (js.length*_),List.flatMap_cons,push_append,
      Gauge.iterate]
    have z := one o a js.length w
    rw [rep.2 f] at z
    rw [Local.add,z,ih _ _ _ g (Ticket.succ rep f),d]

def ids (q : Nat) := (List.finRange q).flatMap (Field.dest q).bits

def finalBits (q : Nat) := Gauge.iterate q (List.replicate (indexWidth q) false)

theorem identity (q w : Nat) (o : Word) (pos : 0 < q) :
    Local.run prog (q*(2*indexWidth q+3))
      (reg .next q w o (List.replicate (indexWidth q) false) []) =
      reg .next 0 w (push (ids q) o) (finalBits q) [] := by
  have rep := Ticket.initial pos
  have e : Tags.field q (build 0) = List.replicate (indexWidth q) false := by
    exact (Gauge.padded q 0 pos).symm
  rw [e] at rep
  have g := ordered (List.finRange q) 0 w o _ (by intro i h; simp) rep
  rw [List.length_finRange] at g
  exact g

theorem final_le (q : Nat) (pos : 0 < q) :
    (finalBits q).length ≤ indexWidth q + 1 := by
  unfold finalBits
  have h : q-1 < q := by omega
  have e : Gauge.iterate q (List.replicate (indexWidth q) false) =
      Ticket.advanceBits (Tags.field q (build (q-1))) := by
    rw [← Gauge.padded _ _ h,← Gauge.last,Nat.sub_add_cancel pos]
  rw [e,Ticket.advanceBits,List.length_reverse]
  have g := growth (Tags.field q (build (q-1))).reverse
  rw [List.length_reverse,(Ticket.initial h).2 h] at g
  exact g

end ATL.Encoding.Listed.Forward.Preamble
