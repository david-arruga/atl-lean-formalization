import ATL.Encoding.ArrivalFeedInvoke

/-! Destination bits are copied in input order. No row boundary
marker or externally supplied destination count is required. -/
namespace ATL.Encoding.Listed.Forward.Feed
open Slices MenuControl
variable {k p : Nat}

theorem destination (i r s c w o v : Word) (n p k d : Nat) :
    run (v.length+1) (st .dest (v++i) r s c w o n p k d 0 v.length 0 0) =
      invoke (aux i (push v r) n p k d 0 0 0 0) (RowMachine.dup s [] c w o) := by
  induction v generalizing r with
  | nil => rfl
  | cons x v ih =>
    rw [List.length_cons,List.cons_append,run]
    change run (v.length+1) (st .dest (v++i) (x::r) s c w o n p k d 0 v.length 0 0) = _
    rw [ih]
    simp [push,List.append_assoc]

def raw (r : Part k p) := r.labels.toList ++ input r.menus ++ r.dest

def rowTime (d u b : Nat) (r : Part k p) :=
  (headerTime p d + ((menuTime r.menus d + (k+1)) +
    ((r.dest.length+1) + (rest u b r + 1)))) + 1

def boundary (u : Nat) (i f c o : Word) (n p k d : Nat) :=
  st .next i f [] c (Stack.unary (indexWidth u)) o n p k d 0 0 0 0

theorem row (d u b : Nat) (r : Part k p) (i f c o : Word) (n : Nat)
    (len : r.dest.length = entries r.menus*d)
    (h : b+entries r.menus ≤ u) (rep : Ticket.Represents u b c) :
    run (rowTime d u b r) (boundary u (raw r ++ i) f c o (n+1) p k d) =
      boundary u i (push r.dest f) (Ticket.finish (ActionBits.store r.menus) c)
        (RowMachine.result u b r o) n p k d := by
  rw [rowTime,raw,List.append_assoc,List.append_assoc,run]
  change run _ (st .labels (r.labels.toList ++ (input r.menus ++ (r.dest ++ i)))
    f [] c (Stack.unary (indexWidth u)) o n p k d 0 0 0 0) = _
  have g := begin_row (input r.menus ++ (r.dest ++ i)) f [] c (Stack.unary (indexWidth u))
    o n k d r.labels.toList
  rw [Vector.length_toList] at g
  rw [add,g,add,menus,add,← len,destination]
  change run _ (invoke _ (prepared u r c o)) = _
  rw [add,call _ _ _ _ _ _ h rep]
  rfl

end ATL.Encoding.Listed.Forward.Feed
