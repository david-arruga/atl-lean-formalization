import ATL.Complexity.BankSelect

/-! Enter the row loop from a validated header and an arbitrary gap.
The bank is derived from the word and is outside its original cells. -/
namespace ATL.Complexity.BankStart
open Encoding Block DecisionLink TapeView BankView BankCopy RowBank BankSelect

theorem empty (w : Word) : supplied 0 w = Machine.initialTape w := by
  funext i
  rw [supplied,if_neg (by omega)]

theorem copy {e : P} {u : Word} (h : Skips e u) (d : Positive) (g w : Word) :
    let a := (u ++ positive.bits d) ++ g
    let s := a ++ w
    ∃ t ≤ 4*(s.length+2)^2, Call (machine e) a.length (Machine.initialTape s)
      t true a.length (supplied d.val s) := by
  obtain ⟨t,le,p⟩ := path h d g w
  have x := TapeShift.translate ((d.val+1+0 : Nat) : Int) p
  rw [cursor,empty,show d.val+1+0 = 1+d.val by omega,cursor] at x
  exact ⟨t,Nat.le_trans (Nat.le_trans le (quadratic _)) (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (by simp only [List.length_append]; omega) _)),7,x,rfl⟩

theorem states (k p q : Positive) (g w : Word) :
    let a := FieldGap.headers k p q ++ g
    let s := a ++ w
    ∃ t ≤ 4*(s.length+2)^2, Call (machine 2) a.length (Machine.initialTape s)
      t true a.length (supplied q.val s) := by
  simpa only [FieldGap.headers,GameHeaders.bits,List.append_nil,List.append_assoc]
    using copy (BankSelect.states k p) q g w

end ATL.Complexity.BankStart
