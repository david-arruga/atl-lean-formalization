import ATL.Complexity.StampRow

/-! The row bank supplies the iteration count. The list argument
describes the successful trace and is never passed to the machine. -/
namespace ATL.Complexity.StampLoop
open Encoding Block RowTrack DecisionLink RowBank StampRow RowOffsets
variable (k p q : Positive)
local notation "Row" => GameRow k.val p.val q.val

theorem run (rs : List Row) (g w : Word) (m : Marks)
    (ne : rs ≠ []) (room : rs.length ≤ (FieldGap.headers k p q ++ g ++
      ((rs.map GameRow.bits).flatten ++ w)).length) :
    let a := FieldGap.headers k p q ++ g
    let ws := rs.map GameRow.bits
    let s := a ++ (ws.flatten ++ w)
    ∃ t ≤ rs.length * cost s.length,
      Call StampRow.machine a.length (StampRow.image m (supplied rs.length s))
        t true (a.length+ws.flatten.length : Nat)
        (StampRow.image (OpPositions.marks m (starts a.length ws)) (Machine.initialTape s)) := by
  induction rs generalizing g m with
  | nil => contradiction
  | cons r rs ih =>
    let a := FieldGap.headers k p q ++ g
    let ws := rs.map GameRow.bits
    let u := ws.flatten ++ w
    let s := a ++ (r.bits ++ u)
    let m' := RowTrack.set m a.length
    simp only [List.map_cons,List.flatten_cons,List.length_cons,List.append_assoc r.bits,
      starts,OpPositions.marks] at room ⊢
    obtain ⟨t,l,x,y⟩ := StampRow.one k p q g r u rs.length m room
    have e : FieldGap.headers k p q ++ (g ++ r.bits) = a ++ r.bits := (List.append_assoc ..).symm
    have endPos : a.length+(r.bits ++ ws.flatten).length =
        a.length+r.bits.length+ws.flatten.length := by simp [Nat.add_assoc]
    change ∃ t ≤ (rs.length+1)*cost s.length, Call StampRow.machine a.length
      (StampRow.image m (supplied (rs.length+1) s)) t true (a.length+(r.bits ++ ws.flatten).length : Nat)
      (StampRow.image (OpPositions.marks m' (starts (a.length+r.bits.length) ws))
        (Machine.initialTape s))
    rw [endPos,Nat.succ_mul]
    change t+1+BankPop.ticks rs.length (a.length+r.bits.length)+1 ≤ cost s.length at l
    change t+1+BankPop.ticks rs.length ((FieldGap.headers k p q ++ g).length+r.bits.length)+1 ≤ cost s.length at l
    by_cases h : rs = []
    · subst rs
      rw [List.length_nil] at l
      rw [List.length_nil,BankStart.empty] at y
      exact ⟨_,by simp only [List.length_nil,Nat.zero_mul]; omega,DecisionCycle.done x y⟩
    · have rroom : rs.length ≤ (FieldGap.headers k p q ++ (g ++ r.bits) ++
          ((rs.map GameRow.bits).flatten ++ w)).length := by
        rw [e,List.append_assoc a r.bits]
        exact Nat.le_of_succ_le room
      have z := ih (g ++ r.bits) m' h rroom
      dsimp only at z
      rw [e,List.append_assoc a r.bits,List.length_append (as := a) (bs := r.bits)] at z
      obtain ⟨t',le,p0⟩ := z
      change t' ≤ rs.length * cost s.length at le
      rw [decide_eq_true (List.length_pos_iff.mpr h)] at y
      exact ⟨_,by omega,DecisionCycle.again x y p0⟩

end ATL.Complexity.StampLoop
