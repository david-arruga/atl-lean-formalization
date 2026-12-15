import ATL.Complexity.RowOffsets

/-! Address inequalities for the two navigation directions. -/
namespace ATL.Complexity.RowOrder
open Encoding LabelAddress RowOffsets ProgramIndex
variable (x : GameInput)
local notation "State" => Fin x.states.val

def cut (n : Nat) := (header x).length + ((records x).take n).flatten.length

theorem mono {i j : Nat} (h : i ≤ j) : cut x i ≤ cut x j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [cut,List.take_add,List.flatten_append,List.length_append]
  omega

theorem atRow (i : State) : RowLookup.first x i = cut x i.val := by
  rw [RowLookup.first,earlier_eq,List.length_append,cut]

theorem endRows : cut x x.states.val = (data x).length := by
  rw [data_eq,cut,List.take_of_length_le (by simp [records]),List.length_append]

theorem step (i : State) :
    cut x (i.val+1) = cut x i.val+(x.rows i).bits.length := by
  have l : i.val < (records x).length := by simp [records]
  rw [cut,List.take_succ_eq_append_getElem l,List.flatten_append,List.length_append]
  simp [cut,records,List.getElem_finRange,Nat.add_assoc]

theorem inside (i : State) (a : Fin x.atoms.val) :
    RowLookup.first x i ≤ address x i a ∧ address x i a < cut x (i.val+1) := by
  rw [step,← atRow]
  change _ ≤ RowLookup.first x i + a.val ∧ RowLookup.first x i + a.val < _
  simp [GameRow.bits]; omega

theorem strict (i l : State) (h : i.val < l.val) :
    RowLookup.first x i < RowLookup.first x l := by
  obtain ⟨a,b⟩ := inside x i ⟨0,x.atoms.property⟩
  have e := mono x (show i.val+1 ≤ l.val by omega)
  rw [atRow x l]
  omega

theorem between (i : State) (k : Int) (lo : RowLookup.first x i < k)
    (hi : k < cut x (i.val+1)) : marks x k = false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne,marked]
  rintro ⟨l,rfl⟩
  simp only [atRow] at lo hi
  by_cases e : l.val ≤ i.val
  · have := mono x e; omega
  · have := mono x (show i.val+1 ≤ l.val by omega); omega

theorem upper (i : State) : RowLookup.first x i < (data x).length := by
  have e := inside x i ⟨0,x.atoms.property⟩
  have h := mono x (show i.val+1 ≤ x.states.val from i.isLt)
  rw [endRows] at h
  omega

end ATL.Complexity.RowOrder
