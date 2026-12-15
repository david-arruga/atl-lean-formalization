import ATL.Complexity.VisitRestore

/-! Width-independent exit. The visited bits may be any nonempty
prefix of the payload, including the whole payload. -/
namespace ATL.Complexity.FrameExit
open Encoding TapeView WidthControl WidthReturn MenuCarry MenuSweep MenuLayout
open BitSlot MenuCall FrameEntry DecisionLink DecisionSeq

abbrev machine := follow GuardRemoval.remove VisitRestore.restoreTM

def cost (d v r : Nat) := GuardRemoval.cost d (v+r) + (d+v+1)

theorem bound (d v r : Nat) : cost d v r ≤ 7*(d+v+r)+14 := by
  unfold cost GuardRemoval.cost
  omega

variable {k : Nat}

theorem layout (u : Word) (d : Menus k) (v r : Word) :
    frame (context u) (fresh d) (window (v ++ r) r) =
      tape ((after u d).reverse ++ stopCell :: (v.map seen ++ raw 3 r)) := by
  rw [frame,(MenuLayout.layout d).2.2,split_window,suffixCells,← List.append_assoc,
    ← List.cons_append,← List.append_assoc,TapeSplice.pad]
  rfl

theorem exit (u : Word) (d : Menus k) (v r : Word) (ne : v ≠ []) :
    Call machine (pos (context u) d+1) (frame (context u) (fresh d) (window (v ++ r) r))
      (cost (bits d).length v.length r.length) true
      (u.length+(bits d).length+v.length : Nat)
      (Machine.initialTape (u ++ (bits d ++ (v ++ r)))) := by
  have a := GuardRemoval.triple (raw 3 u).reverse (bits d) (v.map seen ++ raw 3 r)
    (VisitErase.data [] v r) (VisitErase.data (bits d) v r)
  dsimp only at a
  rw [List.reverse_reverse,List.length_reverse,show (raw 3 u).length = u.length by simp [raw],
    List.length_append (as := v.map seen),List.length_map,
    show (raw 3 r).length = r.length by simp [raw]] at a
  rw [layout,← (lengths u d).2]
  exact pass a (VisitRestore.restore u (bits d) v r ne)

theorem nonempty (q : Nat) (d : Menus k) (f : Joint d → Fin q) :
    (tableBlock q d).bits f ≠ [] := by
  have a := Nat.mul_pos (entries_pos d) (indexWidth_pos q)
  rw [← tableBlock_length d f] at a
  exact List.ne_nil_of_length_pos a

end ATL.Complexity.FrameExit
