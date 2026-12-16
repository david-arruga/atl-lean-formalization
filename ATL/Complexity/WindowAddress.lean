import ATL.Complexity.MenuWindow

/-! The table starts immediately after the actual unary menus.
The guard belongs to a separate track and may overlap a data bit. -/
namespace ATL.Complexity.WindowAddress
open Encoding Block LabelAddress FrameLayout DecisionLink

variable (x : GameInput) (s : Fin x.states.val)
def menu := menus (x.rows s).menus
def base : Int := (WordAddress.start x s : Int) - (menu x s).length - 1

theorem directory :
    ∃ a b : Word, ProgramIndex.data x = a ++ (menu x s ++ b) ∧
      (a.length : Int) = base x s + 1 := by
  let states := List.finRange x.states.val
  let a := (header x ++ earlier x s) ++ (x.rows s).labels.toList
  have l : s.val < states.length := by simp [states]
  have e : states = states.take s.val ++ s :: states.drop (s.val+1) := by
    have h := List.take_append_drop s.val states
    rw [List.drop_eq_getElem_cons l,show states[s.val] = s by
      unfold states; rw [List.getElem_finRange]; rfl] at h
    exact h.symm
  have d : ProgramIndex.data x =
      header x ++ states.flatMap (fun j => (x.rows j).bits) := by
    simp [ProgramIndex.data,ProgramIndex.gap,header,QueryReader.lead,seq_bits,states,rowBlock]
  refine ⟨a,(tableBlock x.states.val (x.rows s).menus).bits (x.rows s).next ++
    ((states.drop (s.val+1)).flatMap (fun j => (x.rows j).bits)),?_,?_⟩
  · rw [e,List.flatMap_append,List.flatMap_cons] at d
    rw [d]
    simp only [a,earlier,states,GameRow.bits,List.append_assoc,menu,menus]
  · simp only [a,header,earlier,List.length_append,List.length_flatMap,GameRow.bits_length,
      Vector.length_toList,positive,putHeader_length,index,putIndex_length,List.length_nil,
      base,WordAddress.start,WordAddress.directoryBits,menu,menus,seq_length,Nat.add_zero]
    omega

theorem before : WordAddress.start x s ≤ (ProgramIndex.data x).length := by
  obtain ⟨a,b,e,h⟩ := directory x s
  rw [e,List.length_append,List.length_append]
  unfold base at h
  omega

theorem locate :
    ∃ a b : Word, encodeGame x = a ++ (menu x s ++ b) ∧
      (a.length : Int) = base x s + 1 := by
  obtain ⟨a,b,e,h⟩ := directory x s
  exact ⟨a,b ++ ProgramIndex.payload x,by rw [ProgramIndex.split,e]; simp,h⟩

theorem data (r : RegionPass.Report x.states.val) (i : Nat) (lt : i < (menu x s).length) :
    (FieldCell.read (ResponseShift.streamOutput x s r (base x s + 1 + i))).2 =
      .input (menu x s)[i] := by
  obtain ⟨a,b,e,h⟩ := locate x s
  rw [ResponseShift.stream_data,← h,HitField.source,if_neg (by omega),e,
    ← Int.natCast_add,Machine.initialTape_get _ _ (by simp; omega),
    List.getElem_append_right (by omega)]
  simp [List.getElem_append_left lt]

end ATL.Complexity.WindowAddress
