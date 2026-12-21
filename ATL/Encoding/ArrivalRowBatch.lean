import ATL.Encoding.ArrivalRowFuel

/-! Composition threads the address, width and growing output. The
budget threshold is exact even when failure occurs in the final row. -/
namespace ATL.Encoding.Listed.Forward.RowMachine
open Slices Tags Wire.Pull.Header
variable {k p : Nat}

def register : Word → List (Part k p) → Word
  | c,[] => c
  | c,r::rs => register (Ticket.finish (ActionBits.store r.menus) c) rs

theorem next (u b : Nat) (r : Part k p) (c : Word) (h : b+entries r.menus ≤ u)
    (rep : Ticket.Represents u b c) :
    Ticket.Represents u (b+entries r.menus) (Ticket.finish (ActionBits.store r.menus) c) := by
  have g : b+(ActionBits.store r.menus).length ≤ u := by rw [Tags.count]; exact h
  have f := (Ticket.batch _ _ _ _ [] g rep).2
  rw [Tags.count] at f
  exact f

theorem short (n t : Nat) (x : State) (lt : n < t)
    (first : ∀ i, (run i x).pc = .done ↔ t ≤ i) :
    (execute n x).1.pc ≠ .done := by
  induction n generalizing t x with
  | zero => exact fun g => Nat.not_le_of_lt lt ((first 0).mp g)
  | succ n ih =>
    have h : x.pc ≠ .done := fun e => by have := (first 0).mp e; omega
    rw [execute,if_neg (by simp [h])]
    cases t with
    | zero => omega
    | succ t => exact ih t _ (by omega) fun i => (first (i+1)).trans Nat.succ_le_succ_iff

theorem exact_batch (n u b : Nat) (rs : List (Part k p)) (c o : Word)
    (h : b+volume rs ≤ u) (rep : Ticket.Represents u b c) :
    drive n rs c (Stack.unary (indexWidth u)) o =
      if elapsed u b rs ≤ n then
        some (MenuControl.push (Tape.directory u (build b) rs).block.out.bits o,
          register c rs,n-elapsed u b rs)
      else none := by
  induction rs generalizing n b c o with
  | nil => simp [drive,elapsed,Tape.directory,MenuControl.push,register]
  | cons r rs ih =>
    change b + (entries r.menus + volume rs) ≤ u at h
    have g : b+entries r.menus ≤ u := by omega
    have e : boot r.labels.toList (MenuControl.input r.menus) c (Stack.unary (indexWidth u)) o =
        start u r c o := rfl
    rw [drive,e,elapsed]
    by_cases le : time u b r ≤ n
    · rw [call _ _ _ _ _ _ g rep le]
      simp only [done,beq_self_eq_true,if_true]
      rw [ih _ _ _ _ (by omega) (next _ _ _ _ g rep),Tape.directory,register]
      simp only [Tape.next,join,MenuControl.push_append,result,Nat.sub_sub]
      split <;> split <;> first | rfl | omega
    · have f := short _ _ _ (Nat.lt_of_not_ge le) (first _ _ _ _ o g rep)
      simp only [beq_iff_eq,f,if_false]
      rw [if_neg (by omega)]

end ATL.Encoding.Listed.Forward.RowMachine
