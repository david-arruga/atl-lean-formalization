import ATL.Complexity.ATSAdaptiveClass

/-! Flipping the final bit preserves every work configuration, every
submitted query and its position in time. No oracle complement is used. -/
namespace ATL.Complexity
open Encoding

namespace ATSOracleTape
variable {n a : Nat} (T : Table n a) (O : Word → Bool)

def flip : Table n a := { T with answer := fun q => (T.answer q).map Bool.not }

theorem flip_tick (x : State n a) : tick (flip T) O x = tick T O x := by
  simp only [tick,flip,issue]
  cases T.answer x.work.control <;> rfl

theorem flip_run (w : Word) (t : Nat) : run (flip T) O w t = run T O w t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,run,ih,flip_tick]

theorem flip_observe (w : Word) (t : Nat) :
    observe (flip T) O w t = (observe T O w t).map Bool.not := by
  rw [observe,flip_run]
  rfl

theorem flip_decides {L : Language} {d : Nat} (h : DecidesWithin T O L d) :
    DecidesWithin (flip T) O (complement L) d := by
  intro w
  obtain ⟨b,e,g⟩ := h w
  refine ⟨!b,by rw [flip_observe,e]; rfl,?_⟩
  rw [complement,← g]
  cases b <;> decide

end ATSOracleTape

theorem InDelta2P.complement_closed {L : Language} (h : InDelta2P L) :
    InDelta2P (complement L) := by
  obtain ⟨O,a,n,b,d,T,e⟩ := h
  exact ⟨O,a,n,b,d,_,ATSOracleTape.flip_decides T O e⟩

end ATL.Complexity
