import ATL.Complexity.FieldExit

/-! A single field machine independent of the number of states.
Its eight work symbols include the five hidden cell values. -/
namespace ATL.Complexity.WideField
open Encoding Block DecisionSeq DecisionLink FieldGap FieldPrep FieldEntry

abbrev machine := follow (follow prep (GapIndex.scanner 5)) FieldReturn.finish

def length (a : Word) (xs : List D) (v w : Word) :=
  a.length+(zone xs v).length+w.length

def budget (n : Nat) := 20*(n+2)^3

theorem allowance (n : Nat) : 16*(n+2)^3 + (4*n+10) ≤ budget n := by
  have t : (n+2)^2 ≤ (n+2)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul] at t
  unfold budget
  omega

theorem scan_bound (k p q : Positive) (xs : List D) (v w : Word) :
    GapIndex.cost (GameHeaders.bits k p q w).length (zone xs v).length ≤
      16*(length (headers k p q) xs v w+2)^3 := by
  have h := GapIndex.cubic (GameHeaders.bits k p q w).length (zone xs v).length
  rw [FieldGap.split,List.length_append] at h ⊢
  rw [show (headers k p q).length+w.length+(zone xs v).length =
    length (headers k p q) xs v w by unfold length; omega] at h
  exact h

theorem valid (k p q : Positive) (xs : List D) (v : Word) (s : Fin q.val)
    (r : Word) (h : safe xs) :
    let a := headers k p q
    let b := putIndex s []
    ∃ t ≤ budget (length a xs v (b ++ r)),
      Call machine (pos a xs) (initial a xs v (b ++ r)) t true
        (pos a xs-1) (initial a xs (v ++ b) r) := by
  let a := headers k p q
  let b := putIndex s []
  have e : putIndex s r = b ++ r := by simp [b,← putIndex_append]
  obtain ⟨t,le,x⟩ := GapIndex.valid k p q s r (gap a (zone xs v)) (congrArg Int.ofNat (size k p q))
  rw [e] at x le
  rw [← show b.length = indexWidth q.val by simp [b,putIndex_length]] at x
  have y := pass (pass (enter k p q xs v (b ++ r) h) x) (FieldExit.exit k p q xs v b r h)
  refine ⟨_,?_,y⟩
  have l := Nat.le_trans le (scan_bound k p q xs v (b ++ r))
  apply Nat.le_trans _ (allowance _)
  simp only [length,zone,List.length_append,List.length_cons,List.length_map,time,
    FieldExit.time,a,b] at *
  omega

theorem invalid (k p q : Positive) (xs : List D) (v w : Word)
    (h : safe xs) (bad : readIndex q.val w = none) :
    let a := headers k p q
    ∃ t ≤ budget (length a xs v w), ∃ j z,
      Call machine (pos a xs) (initial a xs v w) t false j z := by
  let a := headers k p q
  obtain ⟨t,le,j,z,x⟩ := GapIndex.invalid k p q w bad (gap a (zone xs v)) (congrArg Int.ofNat (size k p q))
  have y := fail FieldReturn.finish (pass (enter k p q xs v w h) x)
  refine ⟨_,?_,j,z,y⟩
  have l := Nat.le_trans le (scan_bound k p q xs v w)
  apply Nat.le_trans _ (allowance _)
  simp only [length,zone,List.length_append,List.length_cons,List.length_map,time] at *
  omega

end ATL.Complexity.WideField
