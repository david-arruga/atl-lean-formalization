import ATL.Complexity.NextSweep

/-! A pass visits each selected row exactly once. Distinct sources
suffice for a linear sum even when their endpoint lists repeat. -/
namespace ATL.Complexity.NextPassBound
open WordISA NextCode WordPath IndexMemory NextPass NextSweep GraphBudget
variable (a : Args) (m : Mem) (all : Bool) (t : Fin a.n → Bool)
  (es : WorklistMap.Edges a.n) {B : Nat}

theorem run (len : es.length = a.e) (f : File)
    (v : NextRow.Valid a m all t (Attractor.Indexed.build es).succ B f)
    (l : List (Fin a.n)) (nd : l.Nodup) (ord : ∀ j (h : j < l.length), l[j].val = j)
    (last : l.length = count a all) :
    ∃ d ≤ 7*a.e+18*count a all+2, ∃ g w, IndexSimulation.Same f g ∧
      Stored a all t (Attractor.Indexed.build es).succ w (base all f) l ∧
      Frame (initial m all) w (base all f) (base all f+count a all) ∧
      Path (cpu a) B ⟨.beginPass all,f,m⟩ d ⟨.endPass all,g,replace m all w⟩ := by
  let z := {f with i := 0}
  have eq : IndexSimulation.Same f z := ⟨rfl,rfl⟩
  obtain ⟨d,h,g,w,s,r,o,p⟩ := sweep a m all t _ l z (NextRow.keep v eq) (initial m all)
    (by simpa [z] using ord) (by simp [z,last])
  rw [start] at p
  have b := scanBound es l nd
  unfold cost at h
  unfold scans at b
  refine ⟨d+1,by omega,g,w,s,r,?_,?_⟩
  · rw [show base all z+z.i = base all f by simp [base,z]] at o
    exact o
  · exact .step rfl ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩ p

theorem sources_order (h : a.q ≤ a.n) (j : Nat) (hj : j < (sources a.q a.n h).length) :
    ((sources a.q a.n h)[j]).val = j := by simp [sources]

end ATL.Complexity.NextPassBound
