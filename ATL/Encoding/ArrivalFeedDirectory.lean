import ATL.Encoding.ArrivalFeedRow

/-! One uninterrupted run on all rows, with an arbitrary untouched
suffix. Both outputs are growing stacks and may already have prefixes. -/
namespace ATL.Encoding.Listed.Forward.Feed
open Slices Tags MenuControl Wire.Pull.Header
variable {k p : Nat}

def elapsed (d u : Nat) : Nat → List (Part k p) → Nat
  | _,[] => 0
  | b,r::rs => rowTime d u b r + elapsed d u (b+entries r.menus) rs

def Fits (d : Nat) (rs : List (Part k p)) :=
  ∀ r ∈ rs, r.dest.length = entries r.menus*d

theorem batch (d u b : Nat) (rs : List (Part k p)) (i f c o : Word)
    (len : Fits d rs) (h : b+volume rs ≤ u) (rep : Ticket.Represents u b c) :
    run (elapsed d u b rs) (boundary u (rs.flatMap raw ++ i) f c o rs.length p k d) =
      boundary u i (push (rs.flatMap Part.dest) f) (RowMachine.register c rs)
        (push (Tape.directory u (build b) rs).block.out.bits o) 0 p k d := by
  induction rs generalizing b c f o with
  | nil => rfl
  | cons r rs ih =>
    change b + (entries r.menus + volume rs) ≤ u at h
    have g : b + entries r.menus ≤ u := by omega
    rw [elapsed,List.flatMap_cons,List.append_assoc,List.length_cons,add,
      row _ _ _ _ _ _ _ _ _ (len _ (by simp)) g rep]
    rw [ih _ _ _ _ (fun s hs => len s (List.mem_cons_of_mem _ hs))
      (by omega) (RowMachine.next _ _ _ _ g rep)]
    simp only [Tape.directory,Tape.next,join,RowMachine.register,RowMachine.result,
      List.flatMap_cons,push_append]

theorem address (u b : Nat) (rs : List (Part k p)) (c : Word)
    (h : b+volume rs ≤ u) (rep : Ticket.Represents u b c) :
    Ticket.Represents u (b+volume rs) (RowMachine.register c rs) := by
  induction rs generalizing b c with
  | nil => exact rep
  | cons r rs ih =>
    have e : b+volume (r::rs) = b+entries r.menus+volume rs := (Nat.add_assoc ..).symm
    rw [e] at h ⊢
    exact ih _ _ h (RowMachine.next _ _ _ _ (by omega) rep)

end ATL.Encoding.Listed.Forward.Feed
