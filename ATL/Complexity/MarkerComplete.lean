import ATL.Complexity.MarkerSourcePort
import ATL.Complexity.PortTarget

/-! One propositional variable suffices for EXPTIME-completeness
at every fixed positive number of players. -/
namespace ATL.Complexity.Marker.Single
open Encoding ATSRetained.Family

theorem sourcePort : SourcePort := by
  intro n a M d
  exact ⟨0,0,0,StackPort.target M d⟩

theorem joined (k : Nat) : Joined k := join_of_port k sourcePort

theorem timedPipeline {n a : Nat} (k : Nat) (M : Machine n a) (d : Nat) :
    HardWriter.Timed (pipeline k M d) := by
  rw [show pipeline k M d = _ from funext (pipeline_eq k M d)]
  exact joined k M d

/-- Expose the quantifier order, output bits and both header fields,
including on negative instances of the source language. -/
theorem singleRun {k : Nat} (pos : 0 < k) {L : Language} (h : InEXPTIME L) :
    ∃ n a, ∃ M : Machine n a, ∃ d r b, ∃ T : Transducer r b, ∃ j : Nat,
      ∀ w, ∃ t ≤ (w.length+2)^j, T.FirstHalt w t ∧
        T.output w t = pipeline k M d w ∧ matchesBoth k (T.output w t) ∧
        (language k (T.output w t) ↔ L w) := by
  obtain ⟨d,n,a,M,g⟩ := HardReduction.semantic h
  obtain ⟨r,b,T,j,clock⟩ := timedPipeline k M d
  refine ⟨n,a,M,d,r,b,T,j,fun w => ?_⟩
  obtain ⟨t,le,halt,out⟩ := clock w
  refine ⟨t,le,halt,out,?_⟩
  rw [out]
  refine ⟨?_,(pipeline_iff pos M d w).trans (g w)⟩
  rw [pipeline_eq,SerialMaps.wide,headers]
  exact ⟨rfl,rfl⟩

theorem complete {k : Nat} (pos : 0 < k) :
    InEXPTIME (language k) ∧ HardWriter.Hard (language k) :=
  complete_of_joined pos (joined k)

end ATL.Complexity.Marker.Single
