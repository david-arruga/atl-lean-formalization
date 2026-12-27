import ATL.Complexity.ImplicitValidateFrame

/-! Total recognition of the request. An accepted suffix must consume the entire input. -/
namespace ATL.Complexity.Implicit.Validate
open Encoding Listed ATSPromise ATSRetained.Family Implicit.Stream
open ATSPromise.Checked

open Upper

theorem validIff (p : Packet) :
    valid p ↔ (Wire.frame.run p.word).1.isSome = true ∧
      atomic (players p.word).val (atoms p.word).val (tailOf p.word) := by
  rw [frame_iff]
  constructor
  · rintro ⟨x,w,e,h⟩
    refine ⟨Option.isSome_iff_exists.mpr ⟨_,e⟩,?_⟩
    obtain ⟨_,k,a,_,t⟩ := onFrame x w
    rw [(Wire.frame.exactRead ..).mp e,k,a,t]
    exact h
  · rintro ⟨e,h⟩
    obtain ⟨⟨x,w⟩,d⟩ := Option.isSome_iff_exists.mp e
    obtain ⟨_,k,a,_,t⟩ := onFrame x w
    rw [(Wire.frame.exactRead ..).mp d,k,a,t] at h
    exact ⟨x,w,d,h⟩

theorem syntaxTest : Test ctx valid := by
  obtain ⟨b,k,p,_,w⟩ := checkedFrame ports.1
  exact ((Test.bit b).both (atomic_test k p w)).iff (fun x => (validIff x).symm)

end ATL.Complexity.Implicit.Validate
