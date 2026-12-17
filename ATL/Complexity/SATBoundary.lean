import ATL.Complexity.SATPending

/-! Advancing by complete tokens from a constructor start never ends
inside a mask or index. The final boundary may be the end blank. -/
namespace ATL.Complexity.SATBoundary
open Encoding Instructions OpPositions SATIndex SATIntervals
variable {k p : Nat}

private theorem next (ops : List (Op k p)) (u : Word) (i : Nat)
    (hi : i ∈ starts u.length ops) (o : Op k p) (r : Word)
    (h : (u ++ bits ops).drop i = put o r) :
    i+(put o []).length ∈ starts u.length ops ∨
    i+(put o []).length = (u ++ bits ops).length := by
  induction ops generalizing u with
  | nil => simp [starts] at hi
  | cons a os ih =>
    rw [starts] at hi ⊢
    rw [show bits (a :: os) = put a (bits os) from rfl] at h ⊢
    rcases List.mem_cons.mp hi with rfl | m
    · rw [List.drop_left] at h
      have e := congrArg (Instructions.read k p) h
      rw [read_put,read_put] at e
      cases e
      cases os with
      | nil => right; exact List.length_append.symm
      | cons b bs => left; simp [starts]
    · rw [OpPositions.append a (bits os),← List.append_assoc] at h ⊢
      rw [← List.length_append] at m ⊢
      exact (ih _ m h).imp (List.mem_cons_of_mem _) id

theorem after (x : FormulaInput) (os : List (Op x.players x.atoms)) (r : Word)
    (i : Nat) (hi : i ∈ positions x)
    (h : (encodeFormula x).drop i = bits os ++ r) :
    i+(bits os).length ∈ positions x ∨ i+(bits os).length = (encodeFormula x).length := by
  induction os generalizing i with
  | nil => left; simpa [bits]
  | cons o os ih =>
    have e : bits (o :: os) = put o [] ++ bits os := OpPositions.append ..
    rw [e,List.append_assoc] at h
    rw [e,List.length_append,← Nat.add_assoc]
    have step := next (code x.tree) (data x) i hi o (bits os ++ r)
    rw [show bits (code x.tree) = putTree x.tree [] from same_bits ..,← SATIndex.split,
      OpPositions.append o (bits os ++ r)] at step
    rcases step h with m | endAt
    · exact ih _ m (by rw [← List.drop_drop,h,List.drop_left])
    · right
      have len := congrArg List.length h
      simp only [List.length_drop,List.length_append] at len
      omega

theorem endpoint (x : FormulaInput) (i : Nat)
    (m : (BitTrack.read (result x i)).1 = true) :
    let b := stop x.players x.atoms (encodeFormula x) i
    i < b ∧ ((BitTrack.read (result x b)).1 = true ∨ b = (encodeFormula x).length) := by
  obtain ⟨j,hj,e⟩ := (SATMarks.marked_iff x i).mp m
  have eq : i = j := by omega
  subst j
  obtain ⟨f,_,a,_⟩ := SATIntervals.marked x i m
  obtain ⟨lt,_,size,_⟩ := exact_slice a
  obtain ⟨⟨g,r⟩,read,ef⟩ := Option.map_eq_some_iff.mp a
  change g = f at ef
  subst g
  have endAt := after x (code f) r i hj (by
    rw [(readTree_iff ..).mp read,show bits (code f) = putTree f [] from same_bits ..,
      ← putTree_append,List.nil_append])
  rw [show bits (code f) = payload f from same_bits ..,← size] at endAt
  exact ⟨lt,endAt.imp (fun h => (SATMarks.marked_iff ..).mpr ⟨_,h,rfl⟩) id⟩

end ATL.Complexity.SATBoundary
