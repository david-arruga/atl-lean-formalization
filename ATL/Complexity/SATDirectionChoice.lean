import ATL.Complexity.SATDirectionTape

/-! Dispatch to two restoring programs with different control sizes. -/
namespace ATL.Complexity.SATDirectionChoice
open DecisionLink BitDispatch

variable {a n m k : Nat} (M : Machine n a) (N : Machine m a)

def select (P : Machine k a) :=
  link P (sum M N) (fun b => if b then right n N.start else low m M.start)

theorem first : Embeds M (sum M N) (low m) := by
  intro x live
  simp [Machine.tick,rename,sum,low,retarget,live]

theorem second : Embeds N (sum M N) (right n) := by
  intro x live
  have e : ¬ n+x.control.val < n := by omega
  simp [Machine.tick,rename,sum,right,retarget,live,e]

variable {P : Machine k a} {i j l : Int} {s v w : Tape a} {t u : Nat} {b : Bool}

theorem no (p : Call P i s t false j v) (q : Call M j v u b l w) :
    Call (select M N P) i s (t+u) b l w := by
  obtain ⟨r,h,e⟩ := q
  exact dispatch (K := fun y => if y then right n N.start else low m M.start)
    p (transfer (first M N) h) (by simp [sum,low,e])

theorem yes (p : Call P i s t true j v) (q : Call N j v u b l w) :
    Call (select M N P) i s (t+u) b l w := by
  obtain ⟨r,h,e⟩ := q
  exact dispatch (K := fun y => if y then right n N.start else low m M.start)
    p (transfer (second M N) h) (by simp [sum,right,e,show ¬ n+r.val < n by omega])

end ATL.Complexity.SATDirectionChoice
