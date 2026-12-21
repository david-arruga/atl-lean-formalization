import ATL.Encoding.ArrivalTicketStream

/-! The turn is part of the call. Its last empty test is the first halt. -/
namespace ATL.Encoding.Listed.Forward.Ticket
open MenuControl

def time (u b : Nat) (ps : List Word) :=
  cost (indexWidth u) ps + (1 + (cache u b ps).length) + 1

variable {u b : Nat} {ps : List Word} {c : Word}

theorem before (h : b+ps.length ≤ u) (rep : Represents u b c) :
    Local.run prog (time u b ps - 1) (boot (Layer.stream ps) c) =
      st .turn (cache u b ps) [] (finish ps c) [] 0 := by
  rw [time,Nat.add_sub_cancel,boot,Local.add,(batch u b ps c [] h rep).1,
    Nat.add_comm 1,Local.run]
  have z := turn [] (push (cache u b ps) []) (finish ps c)
  simp [push] at z
  simp only [push,List.append_nil]
  exact z

theorem ready (h : b+ps.length ≤ u) (rep : Represents u b c) :
    Local.run prog (time u b ps) (boot (Layer.stream ps) c) =
      done (cache u b ps) (finish ps c) := by
  rw [show time u b ps = (time u b ps-1)+1 from rfl,Local.add,before h rep]
  rfl

theorem first (h : b+ps.length ≤ u) (rep : Represents u b c) (t : Nat) :
    prog.final (Local.run prog t (boot (Layer.stream ps) c)).pc = true ↔ time u b ps ≤ t := by
  constructor
  · intro f
    apply Classical.byContradiction
    intro late
    let x := boot (Layer.stream ps) c
    have le : t ≤ time u b ps - 1 := by omega
    have r := Local.extend prog (show Local.run prog t x = Local.run prog t x from rfl) f le
    unfold x at r
    rw [before h rep] at r
    rw [← r] at f
    contradiction
  · intro le
    rw [Local.extend _ (ready h rep) rfl le]
    rfl

theorem physical (h : b+ps.length ≤ u) (rep : Represents u b c) :
    Local.after prog (2*time u b ps) (Local.install (boot (Layer.stream ps) c)) =
      Local.install (done (cache u b ps) (finish ps c)) := by
  rw [Local.simulation,ready h rep]

end ATL.Encoding.Listed.Forward.Ticket
