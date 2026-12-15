import ATL.Complexity.GuardRemoval

/-! Return to the first unread bit after the three deletions. The
table is nonempty, so the first visited cell ends the menu scan. -/
namespace ATL.Complexity.VisitRestore
open Encoding TickPath TapeView TapeSweep WidthControl WidthReturn BitSlot

def restoreTM : Machine 3 3 where
  start := 0
  answer p := if p == 2 then some true else none
  transition p x :=
    match x with
    | .work a => ⟨1,.input (a == 1),.right⟩
    | _ => if p == 0 then ⟨0,x,.right⟩ else ⟨2,x,.stay⟩

theorem visited (l : Strip) (v r : Word) (ne : v ≠ []) :
    Path restoreTM (view 0 l (v.map seen ++ suffixCells r)) v.length
      (view 1 ((raw 3 v).reverse ++ l) (suffixCells r)) := by
  cases v with
  | nil => contradiction
  | cons b v =>
    have a := right l (v.map seen ++ suffixCells r) (M := restoreTM)
      (p := 0) (q := 1) (x := seen b) (y := .input b) rfl (by cases b <;> rfl)
    have h := forward v seen Symbol.input (.input b :: l) (suffixCells r)
      (M := restoreTM) (p := 1) rfl (by intro x; cases x <;> rfl)
    rw [List.map_reverse] at h
    simp only [raw,List.map_cons,List.reverse_cons,List.append_assoc,
      List.length_cons,List.cons_append]
    rw [Nat.add_comm]
    exact join a h

theorem path (l : Strip) (d v r : Word) (ne : v ≠ []) :
    Path restoreTM (view 0 l (raw 3 d ++ (v.map seen ++ suffixCells r)))
      (d.length+v.length+1)
      (view 2 ((raw 3 v).reverse ++ ((raw 3 d).reverse ++ l)) (suffixCells r)) := by
  have a := forward d Symbol.input Symbol.input l (v.map seen ++ suffixCells r)
    (M := restoreTM) (p := 0) rfl (by intro; rfl)
  rw [List.map_reverse] at a
  refine join (join a (visited _ v r ne)) ?_
  cases r <;> exact stay _ _ rfl rfl

theorem restore (u d v r : Word) (ne : v ≠ []) :
    DecisionLink.Call restoreTM u.length
      (tape (raw 3 u ++ (raw 3 d ++ (v.map seen ++ raw 3 r))))
      (d.length+v.length+1) true (u.length+d.length+v.length : Nat)
      (Machine.initialTape (u ++ (d ++ (v ++ r)))) := by
  have a := path (raw 3 u).reverse d v r ne
  simp only [view,suffixCells,List.length_append,List.length_reverse,List.reverse_append,
    List.reverse_reverse,← List.append_assoc,TapeSplice.pad] at a
  rw [← input]
  simp only [raw,List.map_append,List.length_map,← List.append_assoc] at a ⊢
  rw [show v.length+d.length+u.length = u.length+d.length+v.length by omega] at a
  exact ⟨2,a,rfl⟩

end ATL.Complexity.VisitRestore
