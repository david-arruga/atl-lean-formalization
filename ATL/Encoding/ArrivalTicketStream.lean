import ATL.Encoding.ArrivalTicketFrame

/-! Framing the complete layer. The register persists across calls. -/
namespace ATL.Encoding.Listed.Forward.Ticket
open MenuControl Wire.Pull.Header

def cost (w : Nat) (ps : List Word) := (ps.map fun p => price p w).sum

def finish (ps : List Word) (c : Word) := ps.foldl (fun w _ => advanceBits w) c

def cache (u b : Nat) (ps : List Word) := Tape.stream (Tags.mark u (build b) ps).1

theorem batch (u b : Nat) (ps : List Word) (c o : Word) (h : b+ps.length ≤ u)
    (rep : Represents u b c) :
    Local.run prog (cost (indexWidth u) ps) (st .header (Layer.stream ps) o c [] 0) =
      st .header [] (push (cache u b ps) o) (finish ps c) [] 0 ∧
    Represents u (b+ps.length) (finish ps c) := by
  induction ps generalizing b c o with
  | nil => exact ⟨rfl,rep⟩
  | cons p ps ih =>
    rw [List.length_cons] at h
    have lt : b < u := by omega
    obtain ⟨e,g⟩ := ih (b+1) (advanceBits c) (push (Tape.frame (p,c)) o)
      (by omega) (succ rep lt)
    have f : cache u b (p::ps) = Tape.frame (p,c) ++ cache u (b+1) ps := by
      rw [digits rep lt]
      rfl
    rw [List.length_cons,show b+(ps.length+1) = b+1+ps.length by omega,
      show cost (indexWidth u) (p::ps) = price p (indexWidth u) + cost (indexWidth u) ps from rfl,
      show Layer.stream (p::ps) = Layer.chunk p ++ Layer.stream ps from rfl,
      Local.add,← rep.2 lt,record,rep.2 lt,e,f,push_append]
    exact ⟨rfl,g⟩

end ATL.Encoding.Listed.Forward.Ticket
