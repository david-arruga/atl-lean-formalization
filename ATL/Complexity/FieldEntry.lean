import ATL.Complexity.FieldPrep

/-! Move from the physical stop to the first unread bit and prepare
the exact virtual input required by the arbitrary-width scanner. -/
namespace ATL.Complexity.FieldEntry
open Encoding Block TickPath TapeView FieldGap FieldPrep

def zone (xs : List D) (v : Word) := xs ++ stop :: v.map seen
def pos (u : Word) (xs : List D) : Int := (u.length : Int)+xs.length
def initial (u : Word) (xs : List D) (v w : Word) :=
  tape (raw 8 u ++ (xs.map showCell ++ tail v w))

def time (a b c : Nat) := 1+b+a+1+a+(b+1)+(c+1)
theorem pad (s : Strip) : tape (s ++ [.blank]) = tape s := by
  funext i
  simp only [tape]
  rw [List.getElem?_append]
  split
  · rfl
  split
  · rfl
  · rename_i h
    rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    cases i.toNat - s.length <;> rfl


theorem shift (s : Strip) (i : Int) : tape (.blank :: s) (i+1) = tape s i := by
  unfold tape
  by_cases h : i < 0
  · rw [if_pos h]
    split
    · rfl
    · rw [show (i+1).toNat = 0 by omega]; rfl
  · rw [if_neg h,if_neg (by omega),show (i+1).toNat = i.toNat+1 by omega]
    rfl

theorem unpad {n : Nat} (p : Fin n) (l r : Strip) :
    TapeShift.shift 1 (view p (l ++ [.blank]) (r ++ [.blank])) =
      ⟨p,l.length,tape (l.reverse ++ r)⟩ := by
  simp only [TapeShift.shift,view,List.reverse_append,List.reverse_singleton,List.nil_append,
    List.cons_append,← List.append_assoc,List.length_append,List.length_singleton,
    Int.natCast_add,Int.natCast_one,Int.add_sub_cancel]
  congr 1
  funext i
  rw [shift,pad]

theorem path (k p q : Positive) (xs : List D) (v w : Word) (h : safe xs) :
    let a := headers k p q
    Path prep (view 0 (prior a xs ++ [.blank]) (tail v w ++ [.blank]))
      (time a.length xs.length v.length)
      (view 6 (((zone xs v).map hide).reverse ++ (raw 8 a).reverse ++ [.blank])
        (raw 8 w ++ [.blank])) := by
  let a := headers k p q
  have x := join (rewind a xs v w) (skip k p q [.blank] (xs.map showCell ++ (tail v w ++ [.blank])))
  have y := cover xs ((raw 8 a).reverse ++ [.blank])
    ((v.map seen).map showCell ++ (raw 8 w ++ [.blank])) h
  have z := visits v w (hide stop :: ((xs.map hide).reverse ++ ((raw 8 a).reverse ++ [.blank])))
  simp only [tail,List.cons_append,List.append_assoc] at x
  simpa only [zone,List.map_append,List.map_cons,List.reverse_append,List.reverse_cons,
    List.append_assoc,List.cons_append,List.nil_append,tail,time,a] using join (join x y) z

theorem enter (k p q : Positive) (xs : List D) (v w : Word) (h : safe xs) :
    let a := headers k p q
    let g := gap a (zone xs v)
    DecisionLink.Call prep (pos a xs) (initial a xs v w) (time a.length xs.length v.length)
      true (g.cut+g.width) (GapTape.expand g (GapIndex.source k p q w)) := by
  have x := TapeShift.translate 1 (path k p q xs v w h)
  rw [unpad,unpad] at x
  dsimp only [GapIndex.source]
  rw [FieldGap.split,expanded]
  simp only [prior,List.reverse_append,List.reverse_reverse,List.length_append,List.length_reverse,
    List.length_map,raw,List.append_assoc,Int.natCast_add] at x
  rw [Int.add_comm (xs.length : Int),Int.add_comm ((zone xs v).length : Int)] at x
  exact ⟨6,x,rfl⟩

end ATL.Complexity.FieldEntry
