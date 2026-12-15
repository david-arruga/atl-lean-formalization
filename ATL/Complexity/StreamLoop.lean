import ATL.Complexity.AppendHit

/-! A true or false truth result is data. Only the next directory
tag controls the loop. Each live handoff is charged. -/
namespace ATL.Complexity.StreamLoop
open Encoding FieldCell FieldDirectory DecisionLink DecisionSeq TickPath HitPrefix

abbrev body := PaintLink.choose AppendCursor.machine SuccessorStep.machine
abbrev loop := DecisionCycle.loop (stop 864 true) body

variable (d : FieldDirectory.Row) (s : Tape 21) (xs : Word)
def stage (n : Nat) := tape (layer d (xs.take n)) s
def Steps (B : Nat) :=
  ∀ n, n < d.count → ∃ t ≤ B, Call body (addr d n) (stage d s xs n) t
    (decide (n+1 < d.count)) (addr d (n+1)) (stage d s xs (n+1))

theorem iterate {B : Nat} (steps : Steps d s xs B) (r n : Nat)
    (len : d.count = n+r+1) :
    ∃ t ≤ (r+1)*(B+2), Call loop (addr d n) (stage d s xs n) t true
      (finish d) (stage d s xs d.count) := by
  induction r generalizing n with
  | zero =>
    obtain ⟨t,l,p⟩ := steps n (by omega)
    rw [decide_eq_false (by omega : ¬ n+1 < d.count),← show d.count = n+1 by omega] at p
    exact ⟨_,by omega,DecisionCycle.done (stopped ..) p⟩
  | succ r ih =>
    obtain ⟨t,l,p⟩ := steps n (by omega)
    rw [decide_eq_true (by omega : n+1 < d.count)] at p
    obtain ⟨u,h,g⟩ := ih (n+1) (by omega)
    exact ⟨_,by rw [Nat.succ_mul]; omega,DecisionCycle.again (stopped ..) p g⟩

def back : Machine 2 864 where
  start := 0
  answer p := if p == 1 then some true else none
  transition _ x := if (read x).1.tag == .first then ⟨1,x,.stay⟩ else ⟨0,x,.left⟩

theorem rewind :
    Call back (finish d) (tape (layer d xs) s) (finish d-d.start+1) true
      d.start (tape (layer d xs) s) := by
  have z : d.start ≤ finish d := Nat.le_trans (Nat.le_add_right ..) (room d d.count)
  let v := tape (layer d xs) s
  have p : Path back ⟨0,finish d,v⟩ ((finish d : Int)-d.start).toNat ⟨0,d.start,v⟩ := by
    apply FieldMotion.descend _ _ (by omega) rfl
    intro i l _
    have ne : tag d i ≠ .first := fun e => by have := (FieldDirectory.first ..).mp e; omega
    simp [back,v,tape,unpack,layer,ne]
  have cmd : back.transition 0 (v d.start) = ⟨1,v d.start,.stay⟩ := by
    simp [back,v,tape,unpack,layer,(FieldDirectory.first d d.start).mpr rfl]
  have g := InputCursor.unchanged rfl (show v d.start = _ from rfl) cmd
  rw [show (d.start : Int)+Motion.stay.offset = d.start by simp [Motion.offset]] at g
  rw [show finish d-d.start = ((finish d : Int)-d.start).toNat by omega]
  exact ⟨_,join p g,rfl⟩

abbrev machine := follow loop back

theorem run {B : Nat} (steps : Steps d s xs B) (len : xs.length = d.count) :
    ∃ t ≤ d.count*(B+2)+(finish d-d.start+1), Call machine d.start
      (tape (layer d []) s) t true d.start (tape (layer d xs) s) := by
  have := d.nonempty
  obtain ⟨t,l,p⟩ := iterate d s xs steps (d.count-1) 0 (by omega)
  rw [show d.count-1+1 = d.count by omega] at l
  have z : addr d 0 = d.start := by simp [addr]
  simp only [stage,z,List.take_zero,← len,List.take_length] at p
  exact ⟨_,Nat.add_le_add_right l _,pass p (rewind d s xs)⟩

end ATL.Complexity.StreamLoop
