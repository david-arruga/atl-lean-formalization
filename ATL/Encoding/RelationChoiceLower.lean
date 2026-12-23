import ATL.Encoding.RelationChoiceWriter

/-! A single reduction per source language suffices simultaneously for
simulation and bisimulation at every positive cap. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph
open ATL.Complexity

theorem writers : Writers :=
  fun M k => ⟨reductionWord M k,SecondTable.logSpace M k,reduction_presents M k⟩

theorem simultaneous {L : Language} (h : InP L) :
    ∃ f, LogSpaceMap f ∧ ∀ (K : Nat), 0 < K → ∀ (back : Bool) (w : Word),
      language K back (f w) ↔ L w := by
  obtain ⟨k,n,a,M,dec⟩ := h
  exact ⟨reductionWord M k,SecondTable.logSpace M k,
    fun K pos back w => reduction_iff M dec K pos back w⟩

theorem hard (K : Nat) (pos : 0 < K) (back : Bool) : PHard (language K back) :=
  hard_of_writers writers K pos back

theorem zero_empty (back : Bool) (w : Word) : ¬ language 0 back w := by
  intro h
  obtain ⟨z,_,bound,_⟩ := (limited_iff 0 w back true).mp h
  exact Nat.not_lt_of_ge bound z.left.players.property

theorem hard_iff (K : Nat) (back : Bool) : PHard (language K back) ↔ 0 < K := by
  refine ⟨fun h => ?_,fun pos => hard K pos back⟩
  cases K with
  | succ k => exact Nat.succ_pos k
  | zero =>
    let yes : Machine 1 0 := ⟨0,fun _ => some true,fun q s => ⟨q,s,.stay⟩⟩
    have all : InP (fun _ => True) :=
      ⟨0,1,0,yes,fun w => ⟨0,Nat.zero_le _,true,⟨rfl,fun _ lt => by omega⟩,by simp⟩⟩
    obtain ⟨f,_,eq⟩ := h _ all
    exact False.elim (zero_empty back (f []) ((eq []).mpr trivial))

end ATL.Encoding.Listed.Relation.ChoiceGraph
