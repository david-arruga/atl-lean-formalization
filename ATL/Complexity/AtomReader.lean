import ATL.Complexity.AtomMark
import ATL.Complexity.TapeReader

/-! The third header supplies the bound. A dummy player-count header
will make this the atom bound in the formula phase. -/
namespace ATL.Complexity.AtomReader
open Encoding Block Skip DecisionSeq TapeReader FieldGap AtomMark

abbrev machine := follow (follow mark WideField.machine) clean
def cost (n : Nat) := 22*(n+2)^3

theorem bound (n : Nat) : 2+WideField.budget n+(2+n+1) ≤ cost n := by
  have t : (n+2)^2 ≤ (n+2)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul] at t
  unfold cost WideField.budget
  omega

theorem size (a g w : Word) :
    WideField.length a (codes g) [] w = (a ++ g ++ [false] ++ w).length := by
  simp [WideField.length,codes,FieldEntry.zone,Nat.add_assoc]; omega

theorem reads (x k p : Positive) (g w : Word) :
    let a := headers x k p ++ g ++ [false]
    Reads machine (a ++ w) a.length (dropValue (index p.val) w) (cost (a ++ w).length) := by
  let a := headers x k p
  let u := a ++ g ++ [false]
  have first := enter a g w
  rw [← List.singleton_append,← List.append_assoc] at first
  have len : u.length = (a ++ g).length+1 := by simp [u,Nat.add_assoc]
  rw [← len] at first
  change Reads machine (u ++ w) u.length _ _
  cases e : readIndex p.val w with
  | none =>
    rw [show dropValue (index p.val) w = none by simp [dropValue,index,e]]
    obtain ⟨t,le,j,v,h⟩ := WideField.invalid x k p (codes g) [] w (safe g) e
    rw [size] at le
    have z := fail clean (pass first h)
    exact ⟨_,Nat.le_trans (Nat.add_le_add_left le 2) (Nat.le_trans (Nat.le_add_right ..)
      (bound (u ++ w).length)),_,_,z⟩
  | some t =>
    obtain ⟨i,r⟩ := t
    rw [show dropValue (index p.val) w = some r by simp [dropValue,index,e]]
    have eq : w = putIndex i [] ++ r := by rw [(readIndex_iff ..).mp e]; simp [← putIndex_append]
    subst w
    obtain ⟨t,le,h⟩ := WideField.valid x k p (codes g) [] i r (safe g)
    rw [size] at le
    have ne : a ≠ [] := by
      apply List.ne_nil_of_length_pos
      rw [FieldGap.size,GameHeaders.consumed]; omega
    have z := pass (pass first h) (restore a g (putIndex i []) r ne)
    rw [← len,← List.length_append,show a ++ g ++ false :: (putIndex i [] ++ r) = u ++ (putIndex i [] ++ r) by simp [u]] at z
    have l := bound (u ++ (putIndex i [] ++ r)).length
    have b := Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left le 2)
      (show 2+(putIndex i []).length+1 ≤ 2+(u ++ (putIndex i [] ++ r)).length+1 by
        simp only [List.length_append]; omega)) l
    exact TapeReader.success (u := u ++ putIndex i []) (by simp [u,a]) (by simp) b z

end ATL.Complexity.AtomReader
