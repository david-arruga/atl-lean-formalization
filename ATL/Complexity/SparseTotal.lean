import ATL.Complexity.SparseReadback

/-! No syntax promise is needed. A successful comparison alone need
not imply well-formedness. Use the independent primitive parser on
the compact intermediate word before reading a tree back. -/
namespace ATL.Complexity.Sparse
open Encoding SingleArena Block.Paper ATSPromise
variable {k : Nat}

def language (pos : 0 < k) (w : Word) : Prop :=
  ∃ f : Expr (Fin k) Nat, w = inputWord f ∧ Satisfiable pos f

open Classical in
noncomputable def total (w : Word) := if checkBack w = w then writer w else [false]

theorem totalTimed : HardWriter.Timed total := by
  open ATSRetained.Family in
    have h : Emit (source 0 0 0) id := input (source 0 0 0) (some ATSOracleTape.Setup.Axis.word)
    have m : Emit (source 0 0 0) total := by
      simpa only [total,show total = (fun w => if checkBack w = w then writer w else [false]) from rfl, id_eq] using
        Marker.chooseWord (Guess.eqTest (checkEmit h) h) (StackPort.output h timed) (fixed _ [false])
    apply Implicit.Projection.port ((source_iff 0 0 0 _).mp m)
    unfold total
    split
    · exact LiteralMachine.nonempty _
    · decide

theorem total_tree (pos : 0 < k) (f : Expr (Fin k) Nat) :
    total (inputWord f) = BlockWriter.Primitive.inputWord (image f) := by
  rw [total,if_pos (show checkBack (inputWord f) = inputWord f from identity (rename bits f) pos),exact pos f]

theorem valid (strict : Bool) (pos : 0 < k) (f : Expr (Fin k) Nat) :
    SingleLiteral.language strict pos (total (inputWord f)) ↔ Satisfiable pos f := by
  rw [total_tree pos,SingleLiteral.onTree,and_iff_right (show strict = true → ¬ SingleLiteral.closed (image f) from fun _ => SingleLiteral.occurs _),equivalent]

theorem readSource (strict : Bool) (pos : 0 < k) {w : Word}
    (h : SingleLiteral.language strict pos (total w)) :
    ∃ f : Expr (Fin k) Nat, w = inputWord f := by
  unfold total at h
  split at h
  · rename_i test
    rw [writer,SingleLiteral.allWords strict pos] at h
    obtain ⟨b,g,e,_⟩ := h
    let z := rename (readName (records (Count.rest w))) g
    refine ⟨rename number z,?_⟩
    rw [inputWord,rename_inverse number bits bits_number]
    rw [checkBack,e,onTree _ g pos] at test
    exact test.symm
  · obtain ⟨_,u,_⟩ := SingleLiteral.shape pos h
    contradiction

theorem allWords (strict : Bool) (pos : 0 < k) (w : Word) :
    SingleLiteral.language strict pos (total w) ↔ language pos w := by
  constructor
  · intro h
    obtain ⟨f,rfl⟩ := readSource strict pos h
    exact ⟨f,rfl,(valid strict pos f).mp h⟩
  · rintro ⟨f,rfl,sat⟩
    exact (valid strict pos f).mpr sat

theorem reduction (strict : Bool) (pos : 0 < k) :
    HardWriter.Reduces (language pos) (SingleLiteral.language strict pos) :=
  ⟨_,totalTimed,allWords strict pos⟩

theorem membership (pos : 0 < k) : InEXPTIME (language pos) :=
  StackPort.preimage (reduction true pos) (SingleLiteral.membership true pos)

end ATL.Complexity.Sparse
