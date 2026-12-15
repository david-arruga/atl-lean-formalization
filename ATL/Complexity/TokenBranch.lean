import ATL.Complexity.TokenCall

/-! A branch accounts for one tag bit. Its two continuations know
the entire consumed tag prefix, including the zero needed by AtomMark. -/
namespace ATL.Complexity.TokenBranch
open Encoding Block DecisionLink DecisionSeq TokenCall BitDispatch RowBank

def fork (f g : Parser) : Parser
  | [] => none
  | false :: r => f r
  | true :: r => g r

variable {n m : Nat} {M : Machine n 9} {N : Machine m 9} {k p : Positive}
  {f g : Parser} {tag : Word} {B : Nat → Nat}

theorem peek (a w : Word) (j : Nat) :
    InputCursor.At (supplied j (a ++ w)) a.length w := by
  have x := InputCursor.skip a (InputCursor.start 9 (a ++ w))
  rw [Int.zero_add] at x
  intro i hi
  rw [supplied,if_neg (by omega)]
  exact x i hi

theorem reject (k p : Positive) (tag : Word) (B : Nat → Nat) :
    Spec k p (stop 9 false) tag (fun _ => none) B := by
  intro u w j _ h
  exact ⟨0,Nat.zero_le _,_,_,stopped ..,by simp⟩

theorem choice (x : Spec k p M (tag ++ [false]) f B) (y : Spec k p N (tag ++ [true]) g B) :
    Spec k p (branch M N) tag (fork f g) (fun n => 1+B n) := by
  intro u w j
  let a := headWord k p u tag
  have next {s : Nat} {L : Machine s 9} {b : Bool} {r : Parser}
      (spec : Spec k p L (tag ++ [b]) r B) (t : Word) :
      j ≤ (a ++ b :: t).length+1 →
      Runs L (a ++ b :: t) (a.length+1) j (r t) (B (a ++ b :: t).length) := by
    have eq : headWord k p u (tag ++ [b]) = a ++ [b] := by simp [a,headWord]
    have z := spec u t j
    dsimp only at z
    rw [eq,List.append_assoc,List.singleton_append,List.length_append (as := a) (bs := [b])] at z
    exact z
  intro _ h
  have z := peek a w j
  cases w with
  | nil => exact ⟨1,Nat.le_add_right ..,_,_,blank M N (InputCursor.empty z),by simp [fork]⟩
  | cons b t =>
    cases b with
    | false =>
      obtain ⟨l,le,i,v,c,d⟩ := next x t h
      rw [Int.natCast_add,Int.natCast_one] at c
      exact ⟨_,Nat.add_le_add_left le 1,i,v,zero N (InputCursor.head z) c,d⟩
    | true =>
      obtain ⟨l,le,i,v,c,d⟩ := next y t h
      rw [Int.natCast_add,Int.natCast_one] at c
      exact ⟨_,Nat.add_le_add_left le 1,i,v,one M (InputCursor.head z) c,d⟩

end ATL.Complexity.TokenBranch
