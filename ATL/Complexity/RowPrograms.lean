import ATL.Complexity.RowCalls

/-! Charge the terminal width comparison. The prefix program
accepts arbitrary old frames, including a previous row's frames. -/
namespace ATL.Complexity.RowPrograms
open WordPath PrefixMachine EndpointLeaf ActiveMenus RankStream
variable {q B : Nat} (d : Config q) (c : EndpointPair.Cursor)
  (xs : List Entry) (v : PrefixRow.Valid d c B xs)
include v

theorem width :
    ∃ n ≤ 7*xs.length+1, ∃ f, Path (WidthCode.cpu d) B
      (WidthCode.encode d ⟨0,1⟩ WordISA.zero) n
      ⟨.done,f,WidthCode.memory d⟩ ∧ f.j = ProposalStream.width d.mask xs := by
  have off := v.bd.offset
  have vol : volume xs ≤ B := by rw [v.aligned]; omega
  obtain ⟨n,k,r,p⟩ := WidthCode.path d
    (PrefixWidth.path d v.bd xs v.fit (Nat.le_of_eq v.depth) vol) WordISA.zero
  rw [v.depth] at p
  have h := v.bd.depth
  refine ⟨n+1,by omega,{r with i := d.height,j := ProposalStream.width d.mask xs},
    join p (.step rfl ⟨h,h⟩ ?_),rfl⟩
  change Path (WidthCode.cpu d) B ⟨if d.height < d.height then .player else .done,_,_⟩ _ _
  rw [if_neg (Nat.lt_irrefl _)]
  exact .refl _

theorem walk (t : Stack) :
    let z := scatter d.row ⟨c,0⟩ (ranks d.mask xs 0)
    ∃ n ≤ 88*volume xs, ∃ u f, Path (WalkCode.cpu d) B
      (WalkCode.encode d ⟨.down d.height 0,t,⟨c,0⟩⟩ WordISA.zero) n
      (WalkCode.encode d ⟨.done,u,z⟩ f) := by
  obtain ⟨u,h,_⟩ := PrefixTrace.walk d v.bd xs v.fit (Nat.le_of_eq v.depth)
    0 t ⟨c,0⟩ (by simp [v.aligned]) (by simp [v.aligned])
      (by rw [v.aligned]; exact v.rem) v.top
  rw [v.depth] at h
  have endStep : Path (machine d) B ⟨.up d.height,u,scatter d.row ⟨c,0⟩ (ranks d.mask xs 0)⟩ 1
      ⟨.done,u,scatter d.row ⟨c,0⟩ (ranks d.mask xs 0)⟩ := by
    refine .step rfl ⟨Nat.le_refl _,v.bd.depth,by simp⟩ ?_
    simp only [machine,tick,if_true]
    exact .refl _
  obtain ⟨n,l,f,p⟩ := WalkTrace.path d (join h endStep) WordISA.zero
  have := PrefixMachine.linear xs
  have := RankStream.linear xs
  exact ⟨n,by omega,u,f,p⟩

end ATL.Complexity.RowPrograms
