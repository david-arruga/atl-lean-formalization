import ATL.Complexity.ExactOutput

/-! At a hole, the suffix is already binary. Fetch the right blank
and pull the suffix one cell left without disturbing its order. -/
namespace ATL.Complexity.ExactDelete
open ExactControl Encoding TapeView TapeSweep TickPath

def cell (z : Option Bool) : C := z.elim .blank Symbol.input

theorem pull (l : Strip21) (ne : l ≠ []) (w : Word) (z : Option Bool) (r : Strip21) :
    Path machine (prev (carry z) (raw 21 w ++ hole :: l) r) (w.length+1)
      (prev 18 l (raw 21 w.reverse ++ cell z :: r)) := by
  induction w generalizing z r with
  | nil =>
    apply back _ ne
    · cases z with
      | none => rfl
      | some b => cases b <;> rfl
    · cases z with
      | none => rfl
      | some b => cases b <;> rfl
  | cons b w ih =>
    have a := back (l := raw 21 w ++ hole :: l) r (by simp) (M := machine)
      (p := carry z) (q := carry (some b)) (x := .input b) (y := cell z)
      (by cases z with
          | none => rfl
          | some c => cases c <;> rfl)
      (by cases z with
          | none => rfl
          | some c => cases c <;> rfl)
    rw [List.reverse_cons,List.length_cons,show w.length+1+1 = 1+(w.length+1) by omega]
    simp only [raw,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append]
    exact join a (ih (some b) (cell z :: r))

theorem pad (w : Strip21) : tape (w ++ [.blank]) = tape w := by
  funext i
  simp only [tape]
  rw [List.getElem?_append]
  split
  · rfl
  split
  · rfl
  · rename_i h
    rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    cases i.toNat - w.length <;> rfl

theorem trim (l r : Strip21) : prev (18 : Q) l (r ++ [.blank]) = prev 18 l r := by
  cases l <;> simp only [prev,view,← List.cons_append,← List.append_assoc,pad]

theorem remove (l : Strip21) (ne : l ≠ []) (w : Word) :
    Path machine (view 18 l (hole :: (raw 21 w ++ [.blank]))) (2*w.length+3)
      (prev 18 l (raw 21 w ++ [.blank])) := by
  have a := forward w Symbol.input Symbol.input (hole :: l) [.blank]
    (M := machine) (p := 19) rfl (by intro; rfl)
  have b := back (l := raw 21 w.reverse ++ hole :: l) [] (by simp)
    (M := machine) (p := 19) (q := 20) (x := .blank) (y := .blank) rfl rfl
  have c := pull l ne w.reverse none [.blank]
  rw [List.reverse_reverse,List.length_reverse] at c
  rw [show 2*w.length+3 = 1+w.length+1+(w.length+1) by omega,← trim l (raw 21 w ++ [Symbol.blank]),
    List.append_assoc]
  exact join (join (join (right _ _ rfl rfl) a) b) c

end ATL.Complexity.ExactDelete
