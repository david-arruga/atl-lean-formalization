import ATL.Complexity.SATGuardContract
import ATL.Complexity.TapeShift

/-! The owner field starts at three, so the append guard sits at two.
Moving the append and erase machines preserves their transition counts. -/
namespace ATL.Complexity.SATAdapterMask
open Encoding DecisionLink DecisionSeq TapeView

def field (w : Word) : Tape 1 := fun i =>
  if i < 3 then .blank else (w[(i-3).toNat]?.map Symbol.input).getD .blank

theorem align (w : Word) :
    (fun i => SATProfileAppend.ready (raw 1 w) (i+(-2))) = field w := by
  funext i
  simp only [SATProfileAppend.ready,tape,field,raw]
  by_cases h : i < 3
  · rw [if_pos h]
    split
    · rfl
    · rw [show (i+ -2).toNat = 0 by omega]; rfl
  · rw [if_neg h,if_neg (by omega : ¬ i+ -2 < 0),
      show (i+ -2).toNat = (i-3).toNat+1 by omega,List.getElem?_cons_succ,List.getElem?_map]

theorem shift {q : Nat} {M : Machine q 1} {w v : Word} {t : Nat}
    (h : Call M 0 (SATProfileAppend.ready (raw 1 w)) t true 0
      (SATProfileAppend.ready (raw 1 v))) : Call M 2 (field w) t true 2 (field v) := by
  obtain ⟨z,p,e⟩ := h
  have b := TapeShift.translate (-2) p
  simp only [TapeShift.shift,align] at b
  exact ⟨_,b,e⟩

def hop (dir : Motion) : Machine 2 1 where
  start := 0
  answer q := if q == 0 then none else some true
  transition _ z := ⟨1,z,dir⟩
def twice (d : Motion) := follow (hop d) (hop d)
def wrap {q : Nat} (M : Machine q 1) := follow (twice .right) (follow M (twice .left))

theorem around {q : Nat} {M : Machine q 1} {s u : Tape 1} {t : Nat}
    (h : Call M 2 s t true 2 u) : Call (wrap M) 0 s (2+(t+2)) true 0 u := by
  have step (d : Motion) (i : Int) (v : Tape 1) :
      Call (hop d) i v 1 true (i+d.offset) v :=
    ⟨1,InputCursor.unchanged (m := d) rfl rfl rfl,rfl⟩
  exact pass (pass (step .right 0 s) (step .right 1 s))
    (pass h (pass (step .left 2 u) (step .left 1 u)))

def append (b : Bool) := wrap (SATProfileAppend.machine (.input b))
def erase := wrap SATProfileErase.machine

theorem add (w : Word) (b : Bool) :
    Call (append b) 0 (field w) (2*w.length+7) true 0 (field (w ++ [b])) := by
  have h := SATProfileAppend.call (.input b) (raw 1 w) (by simp [raw])
  rw [show raw 1 w ++ [.input b] = raw 1 (w ++ [b]) by simp [raw],
    show (raw 1 w).length = w.length by simp [raw]] at h
  rw [show 2*w.length+7 = 2+(2*w.length+3+2) by omega]
  exact around (shift h)

theorem clear (w : Word) :
    Call erase 0 (field w) (2*w.length+7) true 0 (field []) := by
  have h := SATDigitPointer.erase (raw 1 w) (by simp [raw])
  rw [show (raw 1 w).length = w.length by simp [raw]] at h
  rw [show 2*w.length+7 = 2+(2*w.length+3+2) by omega]
  exact around (shift (v := []) h)

end ATL.Complexity.SATAdapterMask
