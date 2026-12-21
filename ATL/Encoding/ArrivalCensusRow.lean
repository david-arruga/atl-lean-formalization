import ATL.Encoding.ArrivalCensusFields

/-! Each state contributes one start and one hit per complete profile.
The labels stay in the original history order below the menu and destinations. -/
namespace ATL.Encoding.Listed.Forward.Census
open MenuControl Slices
variable (i s : Word) (n r p k d b v : Nat)

theorem labels (l : Word) :
    Local.run prog (l.length+1) (st .labels (l++i) s n r l.length k d b 0 0 0 v) =
      st .mask i (push l s) n r 0 k d (b+l.length) 0 0 0 v := by
  induction l generalizing s b with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons,List.cons_append,Local.run]
    change Local.run prog (l.length+1)
      (st .labels (l++i) (x::s) n r l.length k d (b+1) 0 0 0 v) = _
    rw [ih]
    simp [push,List.append_assoc,show b+1+l.length = b+(l.length+1) by omega]

theorem mask :
    Local.run prog (b+1) (st .mask i s n r p k d b 0 0 0 v) =
      st (.menu .player) i s n r (p+b) k d 0 1 0 0 v := by
  induction b generalizing p with
  | zero => rfl
  | succ b ih =>
    rw [show p+b.succ = p+1+b by omega]
    exact ih (p+1)

def rowTime {k p : Nat} (d : Nat) (y : Part k p) :=
  ((p+1) + ((p+1) + ((Feed.menuTime y.menus 1 + ((k+1)+1)) +
    (entries y.menus*(2*d+3)+1)))) + 1

theorem row (y : Part k p) (len : y.dest.length = entries y.menus*d) :
    Local.run prog (rowTime d y) (boundary (Feed.raw y ++ i) s (n+1) r p k d v) =
      boundary i (push (Feed.raw y) s) n (r+1) p k d (v+1+entries y.menus) := by
  have g := labels (input y.menus ++ (y.dest ++ i)) s n (r+1) k d 0 (v+1) y.labels.toList
  rw [Vector.length_toList,Nat.zero_add] at g
  rw [rowTime,Feed.raw,List.append_assoc,List.append_assoc,Local.run]
  change Local.run prog _ (st .labels (y.labels.toList ++ (input y.menus ++ (y.dest ++ i)))
    s n (r+1) p k d 0 0 0 0 (v+1)) = _
  rw [Local.add,g,Local.add,mask,Nat.zero_add,Local.add,menus,destinations _ _ _ _ _ _ _ _ _ _ len,
    push_append,push_append]

end ATL.Encoding.Listed.Forward.Census
