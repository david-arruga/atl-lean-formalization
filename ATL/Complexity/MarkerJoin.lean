import ATL.Complexity.MarkerStages

/-! Isolate the remaining implementation step. Only the specific canonical source, marker pass and widening pass need to be joined. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

namespace Single
open HardWriter HardReduction

noncomputable def pipeline {n a : Nat} (k : Nat) (M : Machine n a) (d : Nat) (w : Word) :=
  SerialMaps.translate (SerialMaps.wide k) (Marker.writer (target M d w))

theorem pipeline_iff {k : Nat} (pos : 0 < k) {n a : Nat} (M : Machine n a) (d : Nat) (w : Word) :
    language k (pipeline k M d w) ↔ CTL.FiniteSatisfiable (encode M w ((w.length+2)^d)) := by
  rw [pipeline,transferOne pos,Marker.correctness,SerialHardness.target_iff]

theorem pipeline_eq {n a : Nat} (k : Nat) (M : Machine n a) (d : Nat) (w : Word) :
    pipeline k M d w = SerialMaps.wide k (reduce (encode M w ((w.length+2)^d))) := by
  have g : Small (encode M w ((w.length+2)^d)) := fragment M _ _ w
  unfold pipeline
  change SerialMaps.translate _ (Marker.writer (SerialHardness.code (encode M w ((w.length+2)^d)))) = _
  rw [exactCode _ g,out,SerialMaps.canonical_map _ _ (small _)]

def Joined (k : Nat) :=
  ∀ {n a : Nat} (M : Machine n a) (d : Nat),
    Timed (fun w : Word => SerialMaps.wide k (reduce (encode M w ((w.length+2)^d))))

theorem complete_of_joined {k : Nat} (pos : 0 < k) (emit : Joined k) :
    InEXPTIME (language k) ∧ Hard (language k) := by
  refine ⟨membership k,fun L h => ?_⟩
  obtain ⟨d,n,a,M,g⟩ := HardReduction.semantic h
  refine ⟨pipeline k M d,?_,fun w => (pipeline_iff pos M d w).trans (g w)⟩
  rw [show pipeline k M d = _ from funext (pipeline_eq k M d)]
  exact emit M d

end Single

end ATL.Complexity.Marker
