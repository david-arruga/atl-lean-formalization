import ATL.Complexity.Transducer
import ATL.Complexity.ATSReplayTape

/-! Reuse the signed tape lemma on a blank extension. The length of
the represented left half is exactly the natural head position, so
even a stored blank is distinguishable from the left boundary. -/
namespace ATL.Complexity.StackPort.Work
open ATSOracleTape Transducer
variable {a : Nat}

def lift (p : Nat) (f : Nat → Symbol a) : Config 1 a :=
  ⟨0,p,fun j => if j < 0 then .blank else f j.toNat⟩

def Valid (p : Nat) (f : Nat → Symbol a) (z : Cells a) : Prop :=
  z.left.length = p ∧ z.Covers (lift p f)

theorem initial : Valid 0 (fun _ => Symbol.blank (extra:=a)) ⟨[],.blank,[]⟩ := by
  refine ⟨rfl,?_,?_,?_⟩ <;> simp [lift,Cells.atDepth]

variable {p : Nat} {f : Nat → Symbol a} {z : Cells a}

theorem current (h : Valid p f z) : z.here = f p := by
  simpa [lift,show ¬(p : Int) < 0 by omega] using h.2.atHead

def clamp (empty : Bool) : Motion → Motion
  | .left => if empty then .stay else .left
  | m => m

theorem advance (h : Valid p f z) (s : Symbol a) (m : Motion) :
    Valid (move p m) (fun j => if j = p then s else f j)
      (z.shift s (clamp z.left.isEmpty m)) := by
  have e : z.left.isEmpty = decide (p = 0) := by rw [← h.1]; cases z.left <;> rfl
  rw [e]
  have coord : (move p m : Int) = (p : Int) + (clamp (decide (p = 0)) m).offset := by
    cases m <;> by_cases hp : p = 0 <;> simp [clamp,move,Motion.offset,hp] <;> omega
  constructor
  · cases m <;> by_cases hp : p = 0 <;> simp [clamp,move,Cells.shift,h.1,hp]
  · have g := Cells.shift_covers h.2 ⟨0,s,clamp (decide (p = 0)) m⟩
    have same : (fun j : Int => if j < 0 then Symbol.blank else
          if j.toNat = p then s else f j.toNat) =
        (fun j : Int => if j = (p : Int) then s else
          if j < 0 then Symbol.blank else f j.toNat) := by
      funext j
      by_cases hj : j < 0
      · simp [hj,show j ≠ (p : Int) by omega]
      · simp [hj,show j.toNat = p ↔ j = (p : Int) by omega]
    unfold lift
    rw [coord,same]
    exact g

end ATL.Complexity.StackPort.Work
