import ATL.Complexity.FreshPayload

/-! Grow the player header before testing positivity. Arbitrary binary
words are covered, including a missing delimiter or an empty atom set. -/
namespace ATL.Complexity.FreshPrepare
open Encoding Block DecisionLink DecisionSeq SATPrefix SATHeaders FreshBranch FreshPayload ValidTag

abbrev machine := follow (ValidInsert.insert 9 true)
  (follow (prepare 9) (follow (HeaderSequence.machine 9 2) FreshPayload.machine))

def budget (n : Nat) := (n+1+(n+1)+1) + (4 + ((n+2) + FreshPayload.cost n))

theorem reject {w : Word} (h : HeaderSequence.read 2 (true :: w) = none) :
    generalSAT w = false := by
  apply (invalid_rejected _ _ 0).2.2.2.1
  rw [decodeFormula_none_iff]
  rintro ⟨x,rfl⟩
  let p : Positive := ⟨x.atoms,x.atoms_pos⟩
  have eq : HeaderSequence.read 2 (true :: encodeFormula x) = some (putTree x.tree []) :=
    (read_iff ..).mpr ⟨count x.players,p,(data x.players p (putTree x.tree [])).symm⟩
  rw [h] at eq
  cases eq

theorem run (w : Word) :
    ∃ t ≤ budget w.length, ∃ ok j s,
      Call machine 0 (Machine.initialTape w) t ok j s ∧ Post w ok j s := by
  have ins := ValidInsert.run 9 true [] w
  simp only [List.nil_append,List.length_cons,List.length_nil,Int.natCast_zero] at ins
  have start := write 9 (true :: w)
  unfold budget
  cases h : HeaderSequence.read 2 (true :: w) with
  | none =>
    obtain ⟨t,_,le,bad⟩ := HeaderSequence.failure (window 9 _) h
    exact ⟨_,Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.le_trans le (Nat.le_add_right ..)) 4) _,false,_,_,
      pass ins (pass start (fail _ bad)),reject h⟩
  | some r =>
    obtain ⟨⟨k,hk⟩,p,e⟩ := (read_iff ..).mp h
    cases k with
    | zero => contradiction
    | succ k =>
      change true :: w = prefixBits (count k) p ++ r at e
      rw [data] at e
      have eq := (List.cons.inj (show true :: w = true :: field k p.val r from e)).2
      obtain ⟨_,_,a⟩ := HeaderSequence.success (window 9 _) h
      rw [Int.zero_add] at a
      have len : (true :: w).length-r.length = (prefixBits (count k) p).length := by
        rw [e,← data k p r,List.length_append,Nat.add_sub_cancel]
      have bound : (prefixBits (count k) p).length ≤ w.length+2 := by
        rw [← len,List.length_cons]; omega
      rw [len] at a
      have tail := FreshPayload.run k p r
      rw [← eq] at tail
      obtain ⟨t,le,ok,j,s,q,post⟩ := tail
      exact ⟨_,Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add bound le) 4) _,
        ok,j,s,pass ins (pass start (pass a q)),post⟩

end ATL.Complexity.FreshPrepare
