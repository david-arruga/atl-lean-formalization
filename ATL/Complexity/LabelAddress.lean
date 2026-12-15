import ATL.Complexity.CopyLabel

/-! Exact data addresses on the indexed tape. The address formula
is a specification. It does not charge or implement row navigation. -/
namespace ATL.Complexity.LabelAddress
open Encoding Block ProgramIndex RegionTape DecisionLink

variable (x : GameInput) (i : Fin x.states.val) (a : Fin x.atoms.val)

def header := positive.bits x.players ++ (positive.bits x.atoms ++
  (positive.bits x.states ++ (index x.states.val).bits x.start))
def earlier := ((List.finRange x.states.val).take i.val).flatMap (fun j => (x.rows j).bits)
def address := (header x ++ earlier x i).length + a.val

theorem row :
    ∃ r, data x = (header x ++ earlier x i) ++ ((x.rows i).labels.toList ++ r) := by
  let states := List.finRange x.states.val
  have l : i.val < states.length := by simp [states]
  have e : states = states.take i.val ++ i :: states.drop (i.val+1) := by
    have h := List.take_append_drop i.val states
    rw [List.drop_eq_getElem_cons l,show states[i.val] = i by
      unfold states; rw [List.getElem_finRange]; rfl] at h
    exact h.symm
  have d : data x = header x ++ states.flatMap (fun j => (x.rows j).bits) := by
    simp [data,gap,header,QueryReader.lead,seq_bits,states,rowBlock]
  rw [d,e,List.flatMap_append,List.flatMap_cons,← List.append_assoc]
  simp only [earlier,states,GameRow.bits,List.append_assoc]
  exact ⟨_,rfl⟩

theorem value :
    address x i a < (data x).length ∧
    (data x)[address x i a]? = some (x.rows i).labels[a.val] := by
  obtain ⟨r,h⟩ := row x i
  rw [h,address]
  constructor
  · simp; omega
  · rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp),List.getElem?_eq_getElem (by simp)]
    simp

theorem source :
    address x i a < (encodeGame x).length ∧
    result x (address x i a) = .input (x.rows i).labels[a.val] := by
  obtain ⟨lt,e⟩ := value x i a
  let j := address x i a
  have cap : j < (encodeGame x).length := by
    rw [ProgramIndex.split,List.length_append]; exact Nat.lt_add_right _ lt
  have no : (BitTrack.read (result x j)).1 = false := by
    apply Bool.eq_false_iff.mpr
    rw [Ne,ProgramMarks.marked_iff]
    rintro ⟨k,mem,eq⟩
    have := ((OpPositions.ordered (data x).length (Instructions.code x.formula)).2 k mem).1
    unfold j at eq; omega
  have read := ProgramMarks.unchanged x j
  have get : (encodeGame x)[j]? = some (x.rows i).labels[a.val] := by
    rw [ProgramIndex.split,List.getElem?_append_left lt]; exact e
  rw [Machine.initialTape,if_neg (by omega),Int.toNat_natCast,get] at read
  obtain ⟨m,b,h⟩ := ReturnMark.valid x j (by omega) (by omega)
  rw [h,BitTrack.unpack] at read no
  have mb : m = false := no
  have bb : b = (x.rows i).labels[a.val] := by simpa using read
  exact ⟨cap,by change result x j = _; rw [h,mb,bb]; rfl⟩

end ATL.Complexity.LabelAddress
