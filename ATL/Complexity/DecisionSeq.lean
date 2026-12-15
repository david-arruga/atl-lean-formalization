import ATL.Complexity.ControlCase
import ATL.Complexity.DecisionLink

/-! Reject immediately on a failed check. Successful checks transfer
directly to the next start control, even on a zero-tick return. -/
namespace ATL.Complexity.DecisionSeq
open TickPath DecisionLink

variable {n m a : Nat} {s v w : Tape a} {i j l : Int} {t u : Nat} {b : Bool}

def stop (a : Nat) (b : Bool) : Machine 1 a where
  start := 0
  answer _ := some b
  transition _ y := ⟨0,y,.stay⟩

theorem stopped (i : Int) (s : Tape a) (b : Bool) : Call (stop a b) i s 0 b i s :=
  ⟨_,.refl _,rfl⟩

def guarded (N : Machine m a) : Machine (m+1) a where
  start := N.start.succ
  answer := ControlCase.pick (some false) N.answer
  transition := ControlCase.pick (fun y => ⟨0,y,.stay⟩)
    (fun q y => retarget Fin.succ (N.transition q y))

theorem embed (N : Machine m a) : Embeds N (guarded N) Fin.succ := by
  intro x live
  simp [guarded,Machine.tick,rename,retarget,live]
  rfl

def entry (N : Machine m a) (ok : Bool) : Fin (m+1) :=
  if ok then N.start.succ else 0

def follow (M : Machine n a) (N : Machine m a) := link M (guarded N) (entry N)

variable {M : Machine n a} {N : Machine m a}

theorem pass (p : Call M i s t true j v) (q : Call N j v u b l w) :
    Call (follow M N) i s (t+u) b l w := by
  obtain ⟨r,h,e⟩ := q
  exact dispatch (K := entry N) (N := guarded N) p (transfer (embed N) h)
    (by simp [guarded,e])

theorem fail (N : Machine m a) (p : Call M i s t false j v) :
    Call (follow M N) i s t false j v :=
  dispatch (K := entry N) (N := guarded N) (u := 0) p (.refl _) rfl

end ATL.Complexity.DecisionSeq
