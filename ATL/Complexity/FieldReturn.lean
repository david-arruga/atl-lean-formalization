import ATL.Complexity.FieldEntry

/-! Mark the newly checked bits on the way back. The hidden zone
ends on the left at the visible terminator of the state count. -/
namespace ATL.Complexity.FieldReturn
open Encoding Block TickPath TapeView TapeSweep FieldGap FieldPrep FieldEntry

def reveal : Cell → Cell
  | .work a => showCell ⟨a.val-3,by omega⟩
  | x => x

def finish : Machine 5 8 where
  start := 0
  answer p := if p == 4 then some true else none
  transition p x :=
    match p.val with
    | 0 => ⟨1,x,.left⟩
    | 1 =>
      match x with
      | .input b => ⟨1,showCell (seen b),.left⟩
      | _ => ⟨2,x,.stay⟩
    | 2 => if x == .input false then ⟨3,x,.right⟩ else ⟨2,reveal x,.left⟩
    | _ => if x == showCell stop then ⟨4,x,.left⟩ else ⟨3,x,.right⟩

theorem five (x : D) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 :=
  (show ∀ y : D, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 by decide) x

theorem recover (z : List D) (l r : Strip) :
    Path finish (prev 2 ((z.map hide).reverse ++ .input false :: l) r) (z.length+1)
      (view 3 (.input false :: l) (z.map showCell ++ r)) := by
  have a := TapeSweep.reverse z.reverse hide showCell (l := .input false :: l) r
    (by simp) (M := finish) (p := 2) rfl (by
      intro x; rcases five x with rfl | rfl | rfl | rfl | rfl <;> rfl)
  rw [List.reverse_reverse,List.length_reverse,List.map_reverse] at a
  exact join a (right _ _ rfl rfl)

theorem cross (xs : List D) (l r : Strip) (h : safe xs) (ne : l ≠ []) :
    Path finish (view 3 l (xs.map showCell ++ showCell stop :: r)) (xs.length+1)
      (prev 4 ((xs.map showCell).reverse ++ l) (showCell stop :: r)) := by
  induction xs generalizing l with
  | nil => exact back _ ne rfl rfl
  | cons x xs ih =>
    have e := h x (by simp)
    have cmd : finish.transition 3 (showCell x) = ⟨3,showCell x,.right⟩ := by
      rcases five x with rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction
    have a := right l (xs.map showCell ++ showCell stop :: r) rfl cmd
    have b := join a (ih (showCell x :: l) (by intro y hy; exact h y (by simp [hy])) (by simp))
    rw [Nat.add_comm 1] at b
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.nil_append,
      List.length_cons,List.cons_append] using b

theorem mark (b r : Word) (l : Strip) (ne : l ≠ []) :
    Path finish (view 0 ((raw 8 b).reverse ++ l) (raw 8 r ++ [.blank])) (1+b.length)
      (prev 1 l ((b.map seen).map showCell ++ (raw 8 r ++ [.blank]))) := by
  have a : Path finish (view 0 ((raw 8 b).reverse ++ l) (raw 8 r ++ [.blank])) 1
      (prev 1 ((raw 8 b).reverse ++ l) (raw 8 r ++ [.blank])) := by
    cases r <;> exact back _ (by simp [ne]) rfl rfl
  have c := TapeSweep.reverse b.reverse Symbol.input (showCell ∘ seen) (l := l)
    (raw 8 r ++ [Symbol.blank]) ne (M := finish) (p := 1) rfl (by intro; rfl)
  rw [List.reverse_reverse,List.length_reverse,List.map_reverse,← List.map_map] at c
  exact join a c

end ATL.Complexity.FieldReturn
