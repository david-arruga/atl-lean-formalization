import ATL.Complexity.PrefixTrack

/-! The width routine never needs the tape before the three headers.
Expose the arbitrary left context in its existing view proof. -/
namespace ATL.Complexity.StoredWidth
open Encoding Block TapeView TickPath DecisionLink DecisionSeq WidthEntry WidthLoop
  WidthReturn WidthPass GameHeaders

def prefixed (xs : Cells 3) (w : Word) : Tape 3 :=
  fun i => tape (xs ++ (raw 3 w ++ [.blank])) (i+xs.length)

theorem leftContext (k p q : Positive) (xs : Cells 3) :
    (zero :: bank (prior k p ++ xs.reverse) (plain (q.val-1))).reverse =
      xs ++ raw 3 (bits k p q []) := by
  rw [← left_cells]
  simp [bank]

theorem finish (k p q : Positive) (xs : Cells 3) (u w : Word) {m : Nat} (c : Fin m) :
    TapeShift.shift xs.length
      (view c (raw 3 u.reverse ++ zero :: bank (prior k p ++ xs.reverse) (plain (q.val-1)))
        (suffixCells w)) =
      ⟨c,(consumed k p q : Int)+u.length,prefixed xs (bits k p q (u ++ w))⟩ := by
  let l := zero :: bank (prior k p ++ xs.reverse) (plain (q.val-1))
  have len : l.length = xs.length+consumed k p q := by
    have e := congrArg List.length (leftContext k p q xs)
    rw [List.length_reverse,List.length_append,raw,List.length_map,GameHeaders.length,
      List.length_nil,Nat.add_zero] at e
    exact e
  have eq : bits k p q (u ++ w) = bits k p q [] ++ (u ++ w) := by simp [GameHeaders.bits]
  change TapeShift.shift _ (view c (raw 3 u.reverse ++ l) _) = _
  rw [TapeShift.shift,view,List.length_append,len,List.reverse_append,
    show l.reverse = _ from leftContext k p q xs,eq]
  simp [raw,suffixCells]
  exact ⟨by omega,by unfold prefixed; simp [raw]⟩

theorem enough (k p q : Positive) (xs : Cells 3) (u w : Word) (len : u.length = indexWidth q.val) :
    let s := prefixed xs (bits k p q (u ++ w))
    let n := (bits k p q (u ++ w)).length
    ∃ t ≤ WidthCheck.limit n, Call WidthCheck.scanner (consumed k p q) s t true
      ((consumed k p q : Int)+u.length) s := by
  let l := prior k p ++ xs.reverse
  let n := (bits k p q (u ++ w)).length
  have cap : q.val-1 + u.length ≤ n := by
    unfold n
    rw [GameHeaders.length,List.length_append]
    unfold consumed
    omega
  obtain ⟨t,le,path⟩ := WidthLoop.success l (plain (q.val-1)) [] u w n
    (by rw [width,len]) (by simpa [plain] using cap)
  have both := TapeShift.translate xs.length (join (enter ..) path)
  rw [List.nil_append,show (plain (q.val-1)).length = q.val-1 by simp [plain]] at both
  have init := finish k p q xs [] (u ++ w) (0 : WidthControl.Label)
  simp only [raw,List.reverse_nil,List.map_nil,List.nil_append,List.length_nil,Int.natCast_zero,
    Int.add_zero] at init
  unfold beginAt l at both
  rw [init] at both
  have rest := TapeShift.translate xs.length (untag (zero :: bank l (plain (q.val-1))) u w)
  unfold l at rest
  rw [finish] at rest
  have pre : Call WidthControl.machine _ (prefixed xs (bits k p q (u ++ w))) _ true
      (TapeShift.shift xs.length (done l (q.val-1) u w)).head
      (TapeShift.shift xs.length (done l (q.val-1) u w)).tape := ⟨14,both,rfl⟩
  have post : Call cleanup _ _ (u.length+1) true _ _ := ⟨15,rest,rfl⟩
  refine ⟨_,?_,pass pre post⟩
  change _ ≤ WidthCheck.limit n
  have grow := Nat.mul_le_mul_right (budget n) (show u.length ≤ n by omega)
  rw [WidthCheck.limit,Nat.succ_mul]
  unfold budget at *
  omega

end ATL.Complexity.StoredWidth
