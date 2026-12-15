import ATL.Complexity.StrideLoop

/-! The marker may remain on the result track, strictly beyond
the table. The clock has no residual ink at the handoff. -/
namespace ATL.Complexity.StrideHandoff
open Encoding FieldCell FieldDirectory StrideTape HitPrefix DecisionLink DecisionSeq

def stage (d : FieldDirectory.Row) (p : Int) (xs : Word) : Layer :=
  fun j => {(layer d xs j) with tag := partialTag d p j}

variable (d : FieldDirectory.Row) (s : Tape 21)

theorem finalStage (xs : Word) : stage d (finish d) xs = layer d xs := by
  funext j
  simp [stage,lastTag,layer]

theorem clock (h : d.clock = true) (p : Int) : aux d p 0 false = stage d p [] := by
  funext j
  simp [stage,layer,aux,h,StrideTape.limit]
  split <;> simp_all

abbrev machine := follow StrideLoop.machine StreamLoop.back

theorem call (h : d.clock = true) :
    ∃ t ≤ (finish d-d.start)*(4*finish d+6)+(finish d-d.start+1),
      Call machine d.start (tape (stage d d.start []) s) t true d.start
        (tape (layer d []) s) := by
  obtain ⟨t,l,p⟩ := StrideLoop.full d s
  rw [state,state,clock d h,clock d h,finalStage] at p
  exact ⟨_,Nat.add_le_add_right l _,pass p (StreamLoop.rewind d s [])⟩

end ATL.Complexity.StrideHandoff
