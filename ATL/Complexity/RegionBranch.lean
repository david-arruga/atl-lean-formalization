import ATL.Complexity.RegionDecision

/-! Dispatch to controls of different sizes. The test can restore its
input before either body starts, with no hidden tape transformation. -/
namespace ATL.Complexity.RegionBranch
open DecisionLink TickPath BitDispatch

variable {n m k a : Nat} (T : Machine k a) (F : Machine n a) (G : Machine m a)

def select (b : Bool) : Fin (n+m) := if b then right n G.start else low m F.start
abbrev machine := link T (sum F G) (select F G)

theorem lowEmbed : Embeds F (sum F G) (low m) := by
  intro x live
  simp [Machine.tick,rename,sum,low,retarget,live]

theorem highEmbed : Embeds G (sum F G) (right n) := by
  intro x live
  have h : ¬ n+x.control.val < n := by omega
  simp [Machine.tick,rename,sum,right,retarget,h,live]

variable {T F G} {s v w : Tape a} {i j l : Int} {t u : Nat} {b : Bool}

theorem leftCall (G : Machine m a) (p : Call T i s t false j v)
    (q : Call F j v u b l w) : Call (machine T F G) i s (t+u) b l w := by
  obtain ⟨r,h,e⟩ := q
  exact dispatch (K := select F G) p (transfer (lowEmbed F G) h) (by simp [sum,low,e])

theorem rightCall (F : Machine n a) (p : Call T i s t true j v)
    (q : Call G j v u b l w) : Call (machine T F G) i s (t+u) b l w := by
  obtain ⟨r,h,e⟩ := q
  exact dispatch (K := select F G) p (transfer (highEmbed F G) h)
    (by simp [sum,right,e,show ¬ n+r.val < n by omega])

end ATL.Complexity.RegionBranch
