import ATL.Complexity.SerialBits

/-! A binary node adds a pending operand. A leaf either consumes a debt
or completes the tree. Borrow through every digit signals completion. -/
namespace ATL.Complexity.Serial
open Encoding BinaryCounter

def shrink : Word → Word
  | [] => []
  | false :: t => true :: shrink t
  | true :: t => false :: t

theorem shrink_length (x : Word) : (shrink x).length = x.length := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp [shrink,ih]

theorem shrink_value (x : Word) (h : value x ≠ 0) : value (shrink x) + 1 = value x := by
  induction x with
  | nil => contradiction
  | cons b x ih =>
    cases b
    · simp [value,shrink] at *
      omega
    · simp [value,shrink]; omega

def borrowRule : Rule := fun _ c =>
  match c.low with
  | none => {write := c,flag := false}
  | some b => {write := setCol false c (!b),flag := !b,move := if b then .stay else .right}

def check (f : Ink → Bool) := Prog.atom fun _ c => {write := c,flag := f c}
def returnFlag (b : Bool) := seq back (pass b)
def decDebt := seq (.loop (.atom borrowRule))
  (.branch (check fun c => c.low.isSome) (returnFlag true) (returnFlag false))

variable {w r : Word} {B : Nat}

theorem borrow_run (y x l : Word) (room : l.length+x.length ≤ B) :
    ∃ j ≤ B, Run w B (.loop (.atom borrowRule)) ⟨r,l.length,bank false (l ++ x) y⟩
      ⟨r,j,bank false (l ++ shrink x) y⟩ false [] ∧
        (bank false (l ++ shrink x) y j).low.isSome = decide (value x ≠ 0) := by
  induction x generalizing l with
  | nil =>
    refine ⟨l.length,by omega,.done (plain (by simp; omega) ?_),?_⟩ <;>
      simp [borrowRule,bank,shrink,value]
  | cons b x ih =>
    cases b
    · have h := Run.atom (r := borrowRule) (s := ⟨r,l.length,bank false (l ++ false :: x) y⟩)
        (a := {write := setCol false (bank false (l ++ false :: x) y l.length) true, move := .right})
        (w := w) (B := B) (by simp [borrowRule,bank]) (show l.length+1 ≤ B by simp at room; omega)
      obtain ⟨j,b,t,e⟩ := ih (l ++ [true]) (by simp at room ⊢; omega)
      simp only [List.append_assoc,List.length_append,List.length_cons,List.length_nil,
        List.cons_append,List.nil_append] at t e
      refine ⟨j,b,.more (v := []) ?_ t,?_⟩
      · simpa only [Bool.false_eq_true,if_false,Option.toList,advance,Transducer.move,
          place false l y x true (false :: x) rfl] using h
      · rw [shrink,e]; simp [value]; omega
    · have h := Run.atom (r := borrowRule) (s := ⟨r,l.length,bank false (l ++ true :: x) y⟩)
        (a := {write := setCol false (bank false (l ++ true :: x) y l.length) false, flag := false})
        (w := w) (B := B) (by simp [borrowRule,bank]) (show l.length ≤ B by omega)
      refine ⟨l.length,by omega,.done ?_,?_⟩
      · simpa only [Bool.false_eq_true,if_false,Option.toList,advance,Transducer.move,
          place false l y x false (true :: x) rfl,shrink] using h
      · simp [bank,shrink,value]

def base (r x y : Word) : State := ⟨r,0,bank true x y⟩

theorem dec_run (x y : Word) (room : y.length ≤ B) :
    Run w B decDebt (base r x y) (base r x (shrink y)) (decide (value y ≠ 0)) [] := by
  obtain ⟨j,b,t,e⟩ := borrow_run (w := w) (r := r) x y [] (by simpa)
  have g : Run w B (check fun c => c.low.isSome)
      ⟨r,j,bank false (shrink y) x⟩ ⟨r,j,bank false (shrink y) x⟩ (decide (value y ≠ 0)) [] := by
    apply plain b
    simp only [← e,List.nil_append]
  have k := thenRun (back_run (r := r) (w := w) false (shrink y) x j b)
    (skip (Nat.zero_le _) (decide (value y ≠ 0)))
  apply thenRun t
  cases h : decide (value y ≠ 0) <;> rw [h] at g k
  · exact no g k
  · exact yes g k

theorem bump_value (x : Word) : value (bump x) = value x + 1 := by
  rw [bump_eq,LengthRegister.next_value]

theorem bump_width (x : Word) (room : x.length ≤ B) (small : value x + 1 < 2^B) :
    (bump x).length ≤ B := by
  rw [bump_eq,LengthRegister.next]
  split
  · rename_i h
    have e := (overflow_iff x).mp h
    simp only [List.length_append,width,List.length_cons,List.length_nil]
    apply Nat.le_of_not_gt; intro h'
    have : x.length = B := by omega
    rw [this] at e
    omega
  · rwa [width]

theorem bump_exact (x : Word) (size : x.length = indexWidth (value x + 1)) :
    (bump x).length = indexWidth (value (bump x) + 1) := by
  have pos : 0 < (bump x).length := by cases x with
    | nil => decide
    | cons b t => cases b <;> simp [bump]
  apply Nat.le_antisymm
  · apply bump_width
    · rw [size,indexWidth_le_iff,bump_value]
      exact ⟨indexWidth_pos _,Nat.le_trans (Nat.le_succ _) (indexWidth_fits _)⟩
    · rw [bump_value]; exact indexWidth_fits _
  · rw [indexWidth_le_iff]
    exact ⟨pos,fits _⟩

end ATL.Complexity.Serial
