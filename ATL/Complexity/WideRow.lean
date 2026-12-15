import ATL.Complexity.WideTable

/-! One complete arbitrary row on the original input, including a
uniform polynomial tick bound and rejection of malformed suffixes. -/
namespace ATL.Complexity.WideRow
open Encoding Block TapeReader DecisionSeq AlphabetLift FieldGap

abbrev machine := follow (extend 5 (CountControl.machine false)) WideTable.machine

theorem lift {n : Nat} {M : Machine n 3} {w : Word} {o : Option Word} {i B : Nat}
    (h : Reads M w i o B) : Reads (extend 5 M) w i o B := by
  cases o with
  | none =>
    obtain ⟨t,le,_,_,a⟩ := h
    have x := AlphabetLift.call 5 a
    rw [AlphabetLift.initial] at x
    exact ⟨t,le,_,_,x⟩
  | some r =>
    obtain ⟨e,l,t,le,a⟩ := h
    have x := AlphabetLift.call 5 a
    rw [AlphabetLift.initial] at x
    exact ⟨e,l,t,le,x⟩

theorem quartic (n : Nat) :
    RowFields.delay n + WideTable.cost n ≤ 40*(n+5)^4 := by
  have f : (n+1)*(20*(n+5)^3) ≤ 20*(n+5)^4 := by
    rw [Nat.mul_left_comm,Nat.pow_succ (n+5) 3,Nat.mul_comm ((n+5)^3)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have g : (n+5)^2 ≤ (n+5)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold WideTable.cost WideCycle.cost WideCycle.limit WideField.budget
  rw [show n+3+2 = n+5 by omega,Nat.mul_add (n+1),Nat.mul_add (n+1) (20*_)]
  have c := MenuFrame.quadratic n
  simp only [RowFields.delay,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,
    Nat.mul_left_comm n 2,Nat.mul_left_comm n 20] at c g ⊢
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_left_comm n 20] at f
  omega

theorem reads (k p q : Positive) (g w : Word) :
    let a := headers k p q ++ g
    Reads machine (a ++ w) a.length (RowScan.row k.val p.val q.val w)
      (40*((a ++ w).length+5)^4) := by
  let a := headers k p q ++ g
  have h := lift (RowFields.mask k p (positive.bits q ++ g) w)
  have eq : positive.bits k ++ (positive.bits p ++ (positive.bits q ++ g)) = a := by
    simp [a,headers,GameHeaders.bits]
  rw [eq] at h
  dsimp only
  rw [← RowReader.agrees,RowReader.parse]
  apply mono _ (quartic _)
  apply chain (N := WideTable.machine) h
  intro t e
  obtain ⟨v,rfl⟩ := (RowScan.mask_iff ..).mp e
  rw [← List.append_assoc a,List.append_assoc (headers k p q) g v.toList,
    List.length_append,Nat.add_sub_cancel]
  simpa only [List.length_append] using WideTable.menu k p q (g ++ v.toList) t

end ATL.Complexity.WideRow
