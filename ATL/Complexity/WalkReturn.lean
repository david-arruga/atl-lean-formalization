import ATL.Complexity.WalkLeaf

namespace ATL.Complexity.WalkReturn
open WordPath WordISA WalkCode
variable {q B : Nat} (d : PrefixMachine.Config q)
local notation "A" => cpu d

theorem enter (t : PrefixMachine.Stack) (s : EndpointLeaf.Sink) (n b : Nat) (r : File)
    (h : n+1 ≤ B) :
    Path A B (encode d ⟨.down (n+1) b,t,s⟩ r) 2
      (encode d ⟨.loop (n+1) b 0,t,s⟩ r) := by
  refine .step rfl ⟨Nat.zero_le _,h⟩ ?_
  change Path A B ⟨if 0 < n+1 then .init else .high,_,_⟩ _ _
  rw [if_pos (Nat.succ_pos _)]
  exact .step rfl ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩ (.refl _)

theorem ascend (t : PrefixMachine.Stack) (s : EndpointLeaf.Sink) (n : Nat) (r : File)
    (h : PrefixMachine.legal d B ⟨.up n,t,s⟩) :
    ∃ k ≤ 11, ∃ f, Path A B (encode d ⟨.up n,t,s⟩ r) k
      (encode d (PrefixMachine.tick d ⟨.up n,t,s⟩) f) := by
  obtain ⟨l,a,g⟩ := h
  have b := Nat.le_trans l a
  rw [PrefixMachine.tick]
  by_cases e : n = d.height
  · rw [if_pos e]
    refine ⟨1,by decide,{r with i := n},.step rfl ⟨b,a⟩ ?_⟩
    change Path A B ⟨if n < d.height then .parent else .done,_,_⟩ _ _
    rw [if_neg (by omega)]
    exact .refl _
  · rw [if_neg e]
    obtain ⟨x,y⟩ := g e
    have z : n+1 ≤ B := by omega
    have o : 1 ≤ B := by omega
    have u : (t (n+1)).2 ≤ B := by omega
    refine ⟨5,by decide,r,.step rfl ⟨b,a⟩ ?_⟩
    change Path A B ⟨if n < d.height then .parent else .done,_,_⟩ _ _
    rw [if_pos (by omega)]
    exact .step rfl ⟨b,o,z⟩ (.step rfl ⟨z,x⟩ (.step rfl ⟨z,u⟩
      (.step rfl ⟨u,o,y⟩ (.refl _))))

end ATL.Complexity.WalkReturn
