import ATL.Complexity.SparseTest

/-! Reject a second distinct name before the general sparse reduction.
The proof also covers malformed records which pass the name policy. -/
namespace ATL.Complexity.Sparse
open Encoding ATSPromise ATSRetained.Family SingleArena Block.Paper
variable {k : Nat}

theorem onSingle (s : Bool) (pos : 0 < k) (f : Expr (Fin k) Nat) :
    single s pos (inputWord f) ↔ oneName s f ∧ Satisfiable pos f := by
  constructor
  · rintro ⟨g,e,h⟩
    exact (injective e).symm ▸ h
  · exact fun h => ⟨f,rfl,h⟩

open Classical in
noncomputable def filterWord (s : Bool) (w : Word) :=
  if acceptable s (records (Count.rest w)) then total w else [false]

theorem filterTimed (s : Bool) : HardWriter.Timed (filterWord s) := by
  have h : Emit (source 0 0 0) id := input (source 0 0 0) (some ATSOracleTape.Setup.Axis.word)
  have a : Emit (source 0 0 0) (filterWord s) :=
    Marker.chooseWord (policyTest (extract (Count.read h).2.2.2) s)
      (StackPort.output h totalTimed) (fixed _ [false])
  apply Implicit.Projection.port ((source_iff 0 0 0 _).mp a)
  unfold filterWord total
  split
  · split
    · exact LiteralMachine.nonempty _
    · decide
  · decide

theorem filterCorrect (s : Bool) (pos : 0 < k) (w : Word) :
    SingleLiteral.language true pos (filterWord s w) ↔ single s pos w := by
  constructor
  · intro h
    unfold filterWord at h
    split at h
    · rename_i cond
      obtain ⟨f,rfl,sat⟩ := (allWords true pos _).mp h
      exact ⟨f,rfl,(policy s f).mp cond,sat⟩
    · obtain ⟨_,u,_⟩ := SingleLiteral.shape pos h
      contradiction
  · rintro ⟨f,rfl,cond,sat⟩
    rw [filterWord,if_pos ((policy s f).mpr cond),valid]
    exact sat

theorem singleUpper (s : Bool) (pos : 0 < k) : InEXPTIME (single s pos) :=
  StackPort.preimage ⟨_,filterTimed s,filterCorrect s pos⟩ (SingleLiteral.membership true pos)

end ATL.Complexity.Sparse
