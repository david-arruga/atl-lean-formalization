import ATL.Complexity.InputCursor

/-! A proof representation of a finite nonblank window. The left list
is nearest first. Every move below is one tick on the integer tape. -/
namespace ATL.Complexity.TapeView
open DecisionLink TickPath Encoding

variable {a n : Nat} {M : Machine n a} {p q : Fin n} {x y z : Symbol a}
abbrev Cells (a : Nat) := List (Symbol a)

def raw (a : Nat) (w : Word) : Cells a := w.map Symbol.input

def tape (xs : Cells a) : Tape a := fun i =>
  if i < 0 then .blank else xs[i.toNat]?.getD .blank

theorem input (w : Word) : tape (raw a w) = Machine.initialTape w := by
  funext i
  simp only [tape,raw,List.getElem?_map,Machine.initialTape]
  split <;> cases w[i.toNat]? <;> rfl

def view (p : Fin n) (l r : Cells a) : Config n a :=
  ⟨p,l.length,tape (l.reverse ++ r)⟩

theorem read (l r : Cells a) (x : Symbol a) :
    tape (l.reverse ++ x :: r) l.length = x := by
  simp only [tape,if_neg (show ¬ (l.length : Int) < 0 by omega),Int.toNat_natCast]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem write (l r : Cells a) (x y : Symbol a) :
    (fun i : Int => if i = l.length then y else tape (l.reverse ++ x :: r) i) =
      tape (l.reverse ++ y :: r) := by
  funext i
  split
  · subst i; exact (read ..).symm
  · rename_i h
    unfold tape
    split
    · rfl
    · by_cases less : i.toNat < l.reverse.length
      · rw [List.getElem?_append_left less,List.getElem?_append_left less]
      · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
        have nz : 0 < i.toNat - l.reverse.length := by rw [List.length_reverse] at *; omega
        cases e : i.toNat - l.reverse.length with
        | zero => omega
        | succ => rfl

theorem right (l r : Cells a) (live : M.answer p = none)
    (cmd : M.transition p x = ⟨q,y,.right⟩) :
    Path M (view p l (x :: r)) 1 (view q (y :: l) r) := by
  have eq : M.tick (view p l (x :: r)) = view q (y :: l) r := by
    simp only [Machine.tick,view,live,read,cmd,write,Motion.offset,List.reverse_cons,
      List.append_assoc,List.singleton_append,List.length_cons,Int.natCast_add,Int.natCast_one]
  rw [← eq]
  exact step live

theorem left (l r : Cells a) (live : M.answer p = none)
    (cmd : M.transition p x = ⟨q,y,.left⟩) :
    Path M (view p (z :: l) (x :: r)) 1 (view q l (z :: y :: r)) := by
  have eq : M.tick (view p (z :: l) (x :: r)) = view q l (z :: y :: r) := by
    simp only [Machine.tick,view,live,read,cmd,write,Motion.offset]
    simp [Int.add_assoc]
  rw [← eq]
  exact step live

theorem stay (l r : Cells a) (live : M.answer p = none)
    (cmd : M.transition p x = ⟨q,y,.stay⟩) :
    Path M (view p l (x :: r)) 1 (view q l (y :: r)) := by
  have eq : M.tick (view p l (x :: r)) = view q l (y :: r) := by
    simp only [Machine.tick,view,live,read,cmd,write,Motion.offset,Int.add_zero]
  rw [← eq]
  exact step live

theorem end_blank (l : Cells a) :
    tape (l.reverse ++ []) l.length = .blank := by
  simp [tape,show ¬ (l.length : Int) < 0 by omega]

end ATL.Complexity.TapeView
