import ATL.Complexity.MaskControl

/-! Inclusive, right-to-left reads on integer tapes. A window says
nothing about either exterior. -/
namespace ATL.Complexity.LeftWindow
open DecisionLink TapeView WidthControl MenuLayout MenuSweep MenuCarry Encoding

variable {α : Type}

def Has (s : Int → α) (i : Int) : List α → Prop
  | [] => True
  | x :: xs => s i = x ∧ Has s (i-1) xs

theorem append (s : Int → α) (i : Int) (xs ys : List α) :
    Has s i (xs ++ ys) ↔ Has s i xs ∧ Has s (i-xs.length) ys := by
  induction xs generalizing i with
  | nil => simp [Has]
  | cons x xs ih =>
    rw [List.cons_append,Has,Has,ih,List.length_cons,and_assoc,
      show i-((xs.length+1 : Nat) : Int) = i-1-xs.length by omega]

theorem framed (xs l r : Strip) :
    Has (tape ((xs ++ l).reverse ++ r)) ((xs.length : Int)+l.length-1) xs := by
  induction xs generalizing r with
  | nil => trivial
  | cons x xs ih =>
    rw [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,Has,
      List.length_cons,show (((xs.length+1 : Nat) : Int)+l.length-1) =
        ((xs ++ l).length : Int) by rw [List.length_append]; omega]
    refine ⟨TapeView.read _ _ _,?_⟩
    rw [List.length_append,Int.natCast_add]
    exact ih _

variable {k : Nat} {d : Menus k} {ds : Digits}

theorem menu (h : Ready d ds) (l r : Strip) :
    Has (MenuCall.frame l ds r) (MenuCall.pos l d) (marks ds ++ [guardCell]) ∧
    MenuCall.frame l ds r (MenuCall.pos l d+1) = stopCell := by
  have a := framed (marks ds ++ [guardCell]) l (stopCell :: r)
  have e : ((marks ds ++ [guardCell]).length : Int)+l.length-1 = MenuCall.pos l d := by
    rw [MenuCall.pos,List.length_append,(bound h).2.2,List.length_singleton]
    omega
  rw [e,List.append_assoc,List.singleton_append] at a
  refine ⟨a,?_⟩
  have g : MenuCall.pos l d+1 = ((marks ds ++ guardCell :: l).length : Int) := by
    rw [MenuCall.pos,List.length_append,(bound h).2.2,List.length_cons]
    omega
  rw [g]
  exact TapeView.read _ _ _

end ATL.Complexity.LeftWindow
