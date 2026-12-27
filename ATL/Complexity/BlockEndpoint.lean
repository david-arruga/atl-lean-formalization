import ATL.Complexity.BlockPrimitiveMap
import ATL.Complexity.MarkerComplete

/-! The two endpoints for a fixed player set. ConcurrentSat permits
arbitrary carriers and finite state-dependent menus. A single uniform
transition table handles every positive header in the full ATL map. -/
namespace ATL.Complexity.BlockWriter
open Encoding ATL.Block Model.Moore
variable {k p : Nat}

def singleton (pos : 0 < k) (w : Word) : Prop :=
  ∃ f : InputFormula k 1, w = encodeFormula ⟨k,1,f⟩ ∧ ConcurrentSat pos f.decode

theorem singleton_eq (pos : 0 < k) : singleton pos = Marker.Single.language k := by
  funext w
  apply propext
  rw [Marker.Single.spec]
  constructor
  · rintro ⟨f,rfl,h⟩
    exact ⟨⟨k,1,f⟩,rfl,rfl,rfl,(Block.finite pos _).mp h⟩
  · rintro ⟨⟨r,b,f⟩,e,hk,hp,h⟩
    change r = k at hk
    change b = 1 at hp
    subst r b
    exact ⟨f,e,(Block.finite pos _).mpr h⟩

/-- SAT-022 in the unrestricted-state semantics. -/
theorem complete (pos : 0 < k) :
    InEXPTIME (singleton pos) ∧ HardWriter.Hard (singleton pos) := by
  rw [singleton_eq]
  exact Marker.Single.complete pos

theorem arbitrary (pos : 0 < k) (f : InputFormula k p) :
    ConcurrentSat pos (Input.out f).decode ↔ ConcurrentSat pos f.decode := by
  rw [Block.finite,Block.finite,Input.correct]

/-- SAT-023 with explicit simultaneous quantification over source
dimensions and formulas. No syntactic flatness or coalition condition. -/
theorem embedding :
    ∃ n a, ∃ T : Transducer n a, ∃ d : Nat,
      ∀ {r b : Nat} (pos : 0 < r) (f : InputFormula r b),
        let w := encodeFormula ⟨r,b,f⟩
        ∃ t ≤ (w.length+2)^d, T.FirstHalt w t ∧
          T.output w t = encodeFormula ⟨r,1,Input.out f⟩ ∧
          (T.output w t).length ≤ bound w.length ∧
          (Input.out f).decode.support = f.decode.support ∧
          (singleton pos (T.output w t) ↔ ConcurrentSat pos f.decode) := by
  obtain ⟨n,a,T,d,h⟩ := timed
  refine ⟨n,a,T,d,fun pos f => ?_⟩
  obtain ⟨t,le,halt,e⟩ := h (encodeFormula ⟨_,_,f⟩)
  refine ⟨t,le,halt,e.trans (onTree f pos),?_,?_,?_⟩
  · rw [e]; exact length _
  · rw [Input.exactTree]
    exact funext fun a => propext (Block.support _ a)
  · rw [singleton_eq,e,onTree f pos,Marker.Single.language,Marker.Single.headers,canonical]
    exact (and_iff_right ⟨rfl,rfl⟩).trans
      ((Input.correct f).trans (Block.finite pos f.decode).symm)

end ATL.Complexity.BlockWriter
