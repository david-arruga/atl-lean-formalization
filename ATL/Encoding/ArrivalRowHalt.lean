import ATL.Encoding.ArrivalRowCleanup

/-! Exact first halt from one copy of the input fields. -/
namespace ATL.Encoding.Listed.Forward.RowMachine
open Slices Stack Wire.Pull.Header
variable {k p : Nat}

def time (u b : Nat) (r : Part k p) :=
  setup r.labels.toList (MenuControl.input r.menus) + (Layer.time r.menus + 1 +
    (Ticket.time u b (ActionBits.store r.menus) + 1 + (MenuControl.duration u b r + 1 +
      ((Tape.stream (MenuControl.items u b r)).length+1+k)))) + 1

def start (u : Nat) (r : Part k p) (c o : Word) :=
  boot r.labels.toList (MenuControl.input r.menus) c (unary (indexWidth u)) o

def result (u b : Nat) (r : Part k p) (o : Word) :=
  MenuControl.push (Tape.render u (build b) r).block.out.bits o

theorem before (u b : Nat) (r : Part k p) (c o : Word) (h : b+entries r.menus ≤ u)
    (rep : Ticket.Represents u b c) :
    run (time u b r - 1) (start u r c o) =
      clearing (Ticket.finish (ActionBits.store r.menus) c) (unary (indexWidth u)) []
        (result u b r o) := by
  have fit : b+(ActionBits.store r.menus).length ≤ u := by rw [Tags.count]; exact h
  rw [time,Nat.add_sub_cancel,start,add,prepare,add,generate,add,frame _ _ _ _ _ _ _ fit rep,add]
  change run _ (run _ (emit _ (Stack.boot _ (Tape.stream (MenuControl.items u b r)) _ _))) = _
  rw [scan _ _ _ _ _ h,erase_all]
  rfl

theorem complete (u b : Nat) (r : Part k p) (c o : Word) (h : b+entries r.menus ≤ u)
    (rep : Ticket.Represents u b c) :
    run (time u b r) (start u r c o) =
      done (Ticket.finish (ActionBits.store r.menus) c) (unary (indexWidth u))
        (result u b r o) := by
  rw [show time u b r = time u b r - 1 + 1 from rfl,add,before _ _ _ _ _ h rep]
  rfl

theorem first (u b : Nat) (r : Part k p) (c o : Word) (h : b+entries r.menus ≤ u)
    (rep : Ticket.Represents u b c) (n : Nat) :
    (run n (start u r c o)).pc = .done ↔ time u b r ≤ n := by
  constructor
  · intro f
    apply Classical.byContradiction
    intro late
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show n ≤ time u b r - 1 by omega)
    have g := before _ _ _ _ o h rep
    rw [e,add,fixed f] at g
    rw [g] at f
    contradiction
  · intro le
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [add,complete _ _ _ _ _ h rep,fixed (by rfl)]
    rfl

end ATL.Encoding.Listed.Forward.RowMachine
