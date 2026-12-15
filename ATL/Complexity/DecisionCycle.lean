import ATL.Complexity.DecisionLink

/-! Alternate a field checker and a counter. False on the checker
rejects. False on the counter signals successful exhaustion. Each
continuing branch pays one stationary tick, even for an empty call. -/
namespace ATL.Complexity.DecisionCycle
open DecisionLink TickPath

variable {n m a : Nat} (M : Machine n a) (N : Machine m a)

def low (m : Nat) (p : Fin n) : Fin (n+m) := ⟨p.val,by omega⟩
def exit (b : Bool) (x : Option Bool) : Option Bool :=
  if x = some false then some b else none

def loop : Machine (n+m) a where
  start := low m M.start
  answer p := if h : p.val < n then exit false (M.answer ⟨p.val,h⟩)
    else exit true (N.answer ⟨p.val-n,by omega⟩)
  transition p x :=
    if h : p.val < n then
      let q : Fin n := ⟨p.val,h⟩
      if M.answer q = some true then ⟨right n N.start,x,.stay⟩
      else retarget (low m) (M.transition q x)
    else
      let q : Fin m := ⟨p.val-n,by omega⟩
      if N.answer q = some true then ⟨low m M.start,x,.stay⟩
      else retarget (right n) (N.transition q x)

theorem checker : Embeds M (loop M N) (low m) := by
  intro x live
  simp [Machine.tick,rename,loop,low,exit,live,retarget]

theorem counter : Embeds N (loop M N) (right n) := by
  intro x live
  have h : ¬ n+x.control.val < n := by omega
  simp [Machine.tick,rename,loop,right,h,exit,live,retarget]

variable {M N} {i j k l : Int} {s v w z : Tape a} {t u r : Nat} {b : Bool}

theorem handoff (N : Machine m a) (p : Call M i s t true j v) :
    Path (loop M N) ⟨(loop M N).start,i,s⟩ (t+1) ⟨right n N.start,j,v⟩ := by
  obtain ⟨q,h,e⟩ := p
  have x : (loop M N).tick ⟨low m q,j,v⟩ = ⟨right n N.start,j,v⟩ := by
    simp [Machine.tick,loop,low,e,exit,Motion.offset]
    funext a; split <;> simp_all
  rw [← x]
  exact join (transfer (checker M N) h) (step (by simp [rename,loop,low,e,exit]))

theorem reject (N : Machine m a) (p : Call M i s t false j v) :
    Call (loop M N) i s t false j v := by
  obtain ⟨q,h,e⟩ := p
  exact ⟨_,transfer (checker M N) h,by simp [loop,low,e,exit]⟩

theorem done (p : Call M i s t true j v) (q : Call N j v u false k w) :
    Call (loop M N) i s (t+1+u) true k w := by
  obtain ⟨c,h,e⟩ := q
  exact ⟨_,join (handoff N p) (transfer (counter M N) h),
    by simp [loop,right,e,exit,show ¬ n+c.val < n by omega]⟩

theorem again (p : Call M i s t true j v) (q : Call N j v u true k w)
    (tail : Call (loop M N) k w r b l z) :
    Call (loop M N) i s (t+1+u+1+r) b l z := by
  obtain ⟨c,h,e⟩ := q
  obtain ⟨d,f,g⟩ := tail
  have lt : ¬ n+c.val < n := by omega
  have x : (loop M N).tick ⟨right n c,k,w⟩ = ⟨(loop M N).start,k,w⟩ := by
    simp [Machine.tick,loop,right,lt,e,exit,Motion.offset]
    funext a; split <;> simp_all
  have y := join (handoff N p) (transfer (counter M N) h)
  rw [← x] at f
  exact ⟨d,join (join y (step (by simp [rename,loop,right,lt,e,exit]))) f,g⟩

end ATL.Complexity.DecisionCycle
