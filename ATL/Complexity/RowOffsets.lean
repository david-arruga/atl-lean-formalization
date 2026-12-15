import ATL.Complexity.RowTrack

/-! Address list for consecutive variable-length records. These lists
are specifications only. The finite control never stores a list. -/
namespace ATL.Complexity.RowOffsets
open Encoding LabelAddress RowLookup ProgramIndex

def starts (i : Nat) : List Word → List Nat
  | [] => []
  | w :: ws => i :: starts (i+w.length) ws

theorem mem (i : Nat) (ws : List Word) (j : Nat) :
    j ∈ starts i ws ↔ ∃ r : Nat, r < ws.length ∧ j = i+(ws.take r).flatten.length := by
  induction ws generalizing i with
  | nil => simp [starts]
  | cons w ws ih =>
    rw [starts,List.mem_cons,ih,List.length_cons]
    constructor
    · rintro (rfl | ⟨r,l,rfl⟩)
      · exact ⟨0,by omega,by simp⟩
      · exact ⟨r+1,by omega,by simp [Nat.add_assoc]⟩
    · rintro ⟨_|r,l,rfl⟩
      · left; simp
      · right; exact ⟨r,by omega,by simp [Nat.add_assoc]⟩

variable (x : GameInput)
def records := (List.finRange x.states.val).map (fun i => (x.rows i).bits)
def locations := starts (header x).length (records x)
def marks := OpPositions.marks BitTrack.clear (locations x)

theorem data_eq : data x = header x ++ (records x).flatten := by
  simp [data,gap,QueryReader.lead,header,Block.seq_bits,records,rowBlock,List.flatMap_def]

theorem earlier_eq (i : Fin x.states.val) :
    earlier x i = ((records x).take i.val).flatten := by
  simp [earlier,records,List.flatMap_def]

theorem location (j : Nat) :
    j ∈ locations x ↔ ∃ i : Fin x.states.val, j = RowLookup.first x i := by
  rw [locations,mem]
  have len : (records x).length = x.states.val := by simp [records]
  rw [len]
  simp only [RowLookup.first,earlier_eq,List.length_append]
  exact ⟨fun ⟨i,l,e⟩ => ⟨⟨i,l⟩,e⟩,fun ⟨i,e⟩ => ⟨i.val,i.isLt,e⟩⟩

theorem marked (j : Int) :
    marks x j = true ↔ ∃ i : Fin x.states.val, j = RowLookup.first x i := by
  rw [marks,OpPositions.marked]
  simp [BitTrack.clear,location]; grind

end ATL.Complexity.RowOffsets
