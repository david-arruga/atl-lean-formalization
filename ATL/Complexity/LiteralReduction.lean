import ATL.Complexity.LiteralWriter

/-! Composition with the literal printer uses the paid stack port.
The same timed writer supports either interpretation of one variable. -/
namespace ATL.Complexity.LiteralMachine
open Encoding Block.Paper BlockWriter.Primitive SingleArena
variable {k : Nat}

theorem nonempty (v : Word) : writer v ≠ [] := by
  by_cases h : ready v
  · obtain ⟨r,pos,f,rfl⟩ := packed h
    rw [exact f pos,inputWord,encodeFormula,putFormula]
    cases r <;> simp [putHeader]
  · rw [reject h]
    decide

theorem after {f : Word → Word} (h : HardWriter.Timed f) :
    HardWriter.Timed (fun w => writer (f w)) := by
  open ATSRetained.Family in
    have g : Emit (source 0 0 0) id := input (source 0 0 0) (some ATSOracleTape.Setup.Axis.word)
    exact Implicit.Projection.port ((source_iff 0 0 0 _).mp (emit (StackPort.output g h))) (nonempty _)

theorem correct (strict : Bool) (pos : 0 < k) (v : Word) :
    SingleLiteral.language strict pos (writer v) ↔ Marker.Single.language k v := by
  constructor
  · intro h
    by_cases b : ready v
    · obtain ⟨r,hr,f,rfl⟩ := packed b
      rw [exact f hr] at h
      have e : r = k := by
        apply Classical.byContradiction
        intro n
        exact SingleLiteral.wrong pos (wire (raise f.decode)) (.inl n) h
      subst r
      rw [← BlockWriter.singleton_eq pos]
      exact ⟨f,rfl,(SingleLiteral.onRaised pos _).mp h⟩
    · rw [reject b] at h
      obtain ⟨_,u,_⟩ := SingleLiteral.shape pos h
      contradiction
  · rw [← BlockWriter.singleton_eq pos]
    rintro ⟨f,rfl,sat⟩
    rw [exact f pos]
    exact (SingleLiteral.onRaised pos f).mpr sat

theorem reduction (strict : Bool) (pos : 0 < k) :
    HardWriter.Reduces (Marker.Single.language k) (SingleLiteral.language strict pos) :=
  ⟨writer,timed,correct strict pos⟩

theorem lift {L : Language} (strict : Bool) (pos : 0 < k)
    (h : HardWriter.Reduces L (Marker.Single.language k)) :
    HardWriter.Reduces L (SingleLiteral.language strict pos) := by
  obtain ⟨f,t,iff⟩ := h
  exact ⟨_,after t,fun w => (correct strict pos (f w)).trans (iff w)⟩

end ATL.Complexity.LiteralMachine
