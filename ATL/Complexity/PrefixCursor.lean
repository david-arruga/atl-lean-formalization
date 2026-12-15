import ATL.Complexity.StoredWidth

/-! Enter the first row with arbitrary finite left storage. Header
and width checks run on the projection, preserving the passive track. -/
namespace ATL.Complexity.PrefixCursor
open Encoding Block DecisionLink DecisionSeq TapeView StoredWidth GameHeaders

def Fits (s : Tape 3) (w : Word) :=
  (∀ i : Int, 0 ≤ i → s i = Machine.initialTape w i) ∧
  ∃ n : Nat, ∀ i : Int, i < -(n : Int) → s i = .blank

theorem represent {s : Tape 3} {w : Word} (h : Fits s w) :
    ∃ xs, s = prefixed xs w := by
  obtain ⟨pos,n,neg⟩ := h
  let xs := List.ofFn fun j : Fin n => s ((j.val : Int)-n)
  have size : xs.length = n := by simp [xs]
  refine ⟨xs,?_⟩
  funext i
  rw [prefixed,size]
  by_cases a : 0 ≤ i
  · rw [pos i a,← TapeSweep.pad]
    unfold tape
    rw [if_neg (by omega),if_neg (by omega),List.getElem?_append_right (show xs.length ≤ (i+n).toNat by omega),
      size,show (i+n).toNat-n = i.toNat by omega]
  · unfold tape
    split
    · exact neg _ (by omega)
    · have l : (i+n).toNat < xs.length := by omega
      rw [List.getElem?_append_left l,List.getElem?_eq_getElem l]
      simp [xs]; congr 1; omega

abbrev reader := follow (GameHeaders.machine 3) WidthCheck.scanner
abbrev machine := PrefixTrack.lift reader

theorem advance (k p q : Positive) (u w : Word) (len : u.length = indexWidth q.val)
    (s : Tape 21) (ok : PrefixTrack.Valid s)
    (fit : Fits (PrefixTrack.view s) (bits k p q (u ++ w))) :
    let n := (bits k p q (u ++ w)).length
    ∃ t ≤ n+WidthCheck.limit n, Call machine 0 s t true (GamePrefix.cut k p q) s := by
  have atZero : InputCursor.At (PrefixTrack.view s) 0 (bits k p q (u ++ w)) := by
    intro i l
    rw [fit.1 _ (by omega)]
    exact InputCursor.start 3 _ i l
  obtain ⟨_,_,a⟩ := HeaderSequence.success atZero (read_bits k p q (u ++ w))
  rw [GameHeaders.length,Nat.add_sub_cancel,Int.zero_add] at a
  obtain ⟨xs,e⟩ := represent fit
  obtain ⟨t,le,z⟩ := enough k p q xs u w len
  rw [← e,len,← Int.natCast_add] at z
  have h := PrefixTrack.call s ok (pass a z)
  refine ⟨_,Nat.add_le_add ?_ le,h⟩
  rw [GameHeaders.length]; omega

end ATL.Complexity.PrefixCursor
