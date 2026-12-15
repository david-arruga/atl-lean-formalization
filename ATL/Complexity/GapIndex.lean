import ATL.Complexity.GapSimulation
import ATL.Complexity.RowHandoff

/-! A uniform state-index check beyond an arbitrary hidden interval.
The virtual tape has the same three headers but no intervening data. -/
namespace ATL.Complexity.GapIndex
open Encoding Block DecisionSeq DecisionLink GameHeaders GapTape GapControl

variable {h : Nat}
abbrev scanner (h : Nat) := sim StartIndex.scanner h
def source (k p q : Positive) (w : Word) := Machine.initialTape (a := 3) (bits k p q w)
def cost (n g : Nat) := StartIndex.total n * (g+2)

theorem cubic (n g : Nat) : cost n g ≤ 16*(n+g+2)^3 := by
  have a := RowHandoff.quadratic n
  have le : StartIndex.total n ≤ 16*(n+2)^2 := Nat.le_trans (Nat.le_add_left ..) a
  rw [show 3 = 2+1 from rfl,Nat.pow_succ,← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.le_trans le (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (by omega) _))) (by omega)

theorem valid (k p q : Positive) (s : Fin q.val) (r : Word)
    (g : Gap h) (e : g.cut = consumed k p q) :
    let w := putIndex s r
    let v := expand g (source k p q w)
    ∃ t ≤ cost (bits k p q w).length g.width,
      Call (scanner h) (g.cut+g.width) v t true (g.cut+g.width+indexWidth q.val) v := by
  obtain ⟨t,le,a⟩ := StartIndex.full_field k p q (putIndex s []) r (by simp [putIndex_length])
  rw [← putIndex_append,List.nil_append] at a le
  rw [readIndex_putIndex,putIndex_length,List.length_nil] at a
  simp only [Option.isSome_some,if_true,Nat.add_zero] at a
  obtain ⟨u,b,x⟩ := GapSimulation.call g a
  rw [addr,addr,if_neg (by omega),if_neg (by omega),← e,
    show g.cut+indexWidth q.val+g.width = g.cut+g.width+indexWidth q.val by omega] at x
  exact ⟨u,Nat.le_trans b (Nat.mul_le_mul_right _ le),x⟩

theorem invalid (k p q : Positive) (w : Word) (bad : readIndex q.val w = none)
    (g : Gap h) (e : g.cut = consumed k p q) :
    ∃ t ≤ cost (bits k p q w).length g.width, ∃ j v,
      Call (scanner h) (g.cut+g.width) (expand g (source k p q w)) t false j v := by
  have pre : ∃ t ≤ StartIndex.total (bits k p q w).length, ∃ j v,
      Call StartIndex.scanner (consumed k p q) (source k p q w) t false j v := by
    by_cases ok : indexWidth q.val ≤ w.length
    · obtain ⟨t,le,a⟩ := StartIndex.full_field k p q (w.take (indexWidth q.val))
        (w.drop (indexWidth q.val)) (by simp [Nat.min_eq_left ok])
      rw [List.take_append_drop] at a le
      rw [bad] at a
      exact ⟨t,le,_,_,a⟩
    · obtain ⟨t,le,j,v,a⟩ := WidthCheck.prepare_short k p q w (by omega)
      exact ⟨t,Nat.le_trans le (Nat.le_add_left ..),j,v,
        fail WidthCheck.scanner (fail CompareControl.compareTM a)⟩
  obtain ⟨t,le,j,v,a⟩ := pre
  obtain ⟨u,b,x⟩ := GapSimulation.call g a
  rw [addr,if_neg (by omega),← e] at x
  exact ⟨u,Nat.le_trans b (Nat.mul_le_mul_right _ le),_,_,x⟩

end ATL.Complexity.GapIndex
