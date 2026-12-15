import ATL.Complexity.AuxErase
import ATL.Complexity.TreeReader

/-! A query checker after two original positive signature headers
and arbitrary data. On success it resets the head and the whole tape. -/
namespace ATL.Complexity.QueryReader
open Encoding Block DecisionLink DecisionSeq AuxHeader

abbrev machine := follow (follow add TreeReader.machine) AuxErase.machine
def cost (n : Nat) := 2*n+5 + 42*(n+5)^5 + (n+6)

theorem bound (n : Nat) : cost n ≤ 45*(n+5)^5 := by
  have x : (n+5)^1 ≤ (n+5)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [Nat.pow_one] at x
  unfold cost
  omega

def lead (k p : Positive) (g : Word) := positive.bits k ++ (positive.bits p ++ g)

theorem augmented (k p : Positive) (g : Word) :
    TokenCall.headWord k p g [] = aux ++ lead k p g := by
  simp only [TokenCall.headWord,FieldGap.headers,GameHeaders.bits,lead,List.append_nil,
    List.append_assoc]
  rfl

theorem reads (k p : Positive) (g w : Word) :
    let a := lead k p g
    let s := a ++ w
    ∃ t ≤ cost s.length, ∃ l v,
      Call machine a.length (Machine.initialTape s) t (TreeScan.valid k.val p.val w) l v ∧
        (TreeScan.valid k.val p.val w = true → l = 0 ∧ v = Machine.initialTape s) := by
  let a := lead k p g
  let s := a ++ w
  have len : s.length = a.length+w.length := List.length_append
  obtain ⟨t,le,l,v,⟨c,x,done⟩,post⟩ := TreeReader.reads k p g w
  rw [augmented,List.append_assoc] at x le post
  have y := TapeShift.translate 2 x
  have head : (((aux ++ a).length : Nat) : Int)-2 = (a.length : Int) := by
    rw [List.length_append,show aux.length = 2 from rfl]; omega
  simp only [TapeShift.shift] at y
  rw [head] at y
  have z := pass (enter a w) (N := TreeReader.machine)
    (b := TreeScan.valid k.val p.val w) (l := l-2) (w := fun i => v (i+2)) (u := t) ⟨c,y,done⟩
  have size : (aux ++ s).length = 2+s.length := List.length_append
  change t ≤ 42*((aux ++ s).length+3)^5 at le
  rw [size,show 2+s.length+3 = s.length+5 by omega] at le
  change ∃ t ≤ cost s.length, ∃ l v, Call machine a.length (Machine.initialTape s) t _ l v ∧ _
  cases e : TreeScan.valid k.val p.val w with
  | false =>
    rw [e] at z
    exact ⟨_,by unfold cost; omega,_,_,fail _ z,by simp⟩
  | true =>
    obtain ⟨lh,vh⟩ := post e
    change l = ((aux ++ s).length : Int) at lh
    rw [e,vh,show l-2 = (s.length : Int) by omega] at z
    exact ⟨_,by unfold cost; omega,_,_,pass z (AuxErase.erase s),by intro; exact ⟨rfl,rfl⟩⟩

end ATL.Complexity.QueryReader
