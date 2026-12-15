import ATL.Complexity.BitDispatch

/-! Reader combinators after the two common signature headers. The
budget depends on the entire original word, even under a branch. -/
namespace ATL.Complexity.HeaderBranch
open Encoding Block Skip DecisionSeq TapeReader BitDispatch

variable {n m : Nat} {k p : Positive} {M : Machine n 3} {N : Machine m 3}
  {f g : Reader} {B C : Nat → Nat}

def Implements (k p : Positive) (M : Machine n 3) (f : Reader) (B : Nat → Nat) :=
  ∀ (u w : Word), let a := positive.bits k ++ (positive.bits p ++ u)
    Reads M (a ++ w) a.length (f w) (B (a ++ w).length)

def select (f g : Reader) : Reader
  | [] => none
  | false :: r => f r
  | true :: r => g r

theorem reject (k p : Positive) (B : Nat → Nat) :
    Implements k p (stop 3 false) (fun _ => none) B := by
  intro u w
  exact ⟨0,Nat.zero_le _,_,_,stopped ..⟩

theorem lift {i b : Nat} {w : Word} {o : Option Word}
    (h : Reads M w (i+1) o b)
    (step : ∀ t c j v, DecisionLink.Call M ((i : Int)+1) (Machine.initialTape w) t c j v →
      DecisionLink.Call N i (Machine.initialTape w) (1+t) c j v) :
    Reads N w i o (1+b) := by
  cases o with
  | none =>
    obtain ⟨t,le,j,v,a⟩ := h
    rw [Int.natCast_add,Int.natCast_one] at a
    exact ⟨_,Nat.add_le_add_left le 1,j,v,step _ _ _ _ a⟩
  | some r =>
    obtain ⟨e,l,t,le,a⟩ := h
    rw [Int.natCast_add,Int.natCast_one] at a
    exact ⟨e,by omega,_,Nat.add_le_add_left le 1,step _ _ _ _ a⟩

theorem choice (h : Implements k p M f B) (j : Implements k p N g C) :
    Implements k p (branch M N) (select f g) (fun n => 1+max (B n) (C n)) := by
  intro u w
  let a := positive.bits k ++ (positive.bits p ++ u)
  have atHead := InputCursor.skip a (InputCursor.start 3 (a ++ w))
  rw [Int.zero_add] at atHead
  have next {s : Nat} {L : Machine s 3} {r : Reader} {D : Nat → Nat}
      (spec : Implements k p L r D) (b : Bool) (t : Word) :
      Reads L (a ++ b :: t) (a.length+1) (r t) (D (a ++ b :: t).length) := by
    have eq : positive.bits k ++ (positive.bits p ++ (u ++ [b])) = a ++ [b] := by simp [a]
    have x := spec (u ++ [b]) t
    dsimp only at x
    rw [eq,List.append_assoc,List.singleton_append,List.length_append (as := a) (bs := [b])] at x
    exact x
  cases w with
  | nil => exact ⟨1,Nat.le_add_right ..,_,_,blank M N (InputCursor.empty atHead)⟩
  | cons b t =>
    cases b with
    | false =>
      apply lift (mono (next h false t) (Nat.le_max_left ..))
      exact fun _ _ _ _ => zero N (InputCursor.head atHead)
    | true =>
      apply lift (mono (next j true t) (Nat.le_max_right ..))
      exact fun _ _ _ _ => one M (InputCursor.head atHead)

end ATL.Complexity.HeaderBranch
