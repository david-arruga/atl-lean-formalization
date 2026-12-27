import ATL.Complexity.MarkerPieces

/-! The output order is prefix order, including both sides of every binary node. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

open ATSPromise ATSPromise.Syntax ATSRetained.Family
variable {k N : Nat}
theorem consume (f : InputFormula k p) (r : Word) (s N : Nat) (t : Nat → Nat)
    (a : FlatSAT.clocked (putTree f r) N t) (P : Word → Word) :
    ∃ n b, FlatSAT.clocked r n b ∧ (sweep k p (s+1) (putTree f r) N t P = (FlatSAT.windows f r).flatMap P ++ sweep k p s r n b P) := by
  induction f generalizing r s N t with
  | atom i =>
    obtain ⟨b,h,e⟩ := shift (Token.atom (k:=k) i r) s a P
    exact ⟨_,_,h,by simpa only [putTree,Nat.add_zero,FlatSAT.windows,List.flatMap_cons,List.flatMap_nil,List.append_nil] using e⟩
  | neg f ih =>
    obtain ⟨_,h,e⟩ := shift (Token.neg (k:=k) (p:=p) _) s a P
    obtain ⟨_,_,u,v⟩ := ih _ s _ _ h
    refine ⟨_,_,u,?_⟩
    rw [FlatSAT.windows,List.flatMap_cons,putTree,e,v,List.append_assoc]
  | next c f ih =>
    obtain ⟨_,h,e⟩ := shift (Token.next (k:=k) (p:=p) c _) s a P
    obtain ⟨_,_,u,v⟩ := ih _ s _ _ h
    refine ⟨_,_,u,?_⟩
    rw [FlatSAT.windows,List.flatMap_cons,putTree,e,v,List.append_assoc]
  | always c f ih =>
    obtain ⟨_,h,e⟩ := shift (Token.always (k:=k) (p:=p) c _) s a P
    obtain ⟨_,_,u,v⟩ := ih _ s _ _ h
    refine ⟨_,_,u,?_⟩
    rw [FlatSAT.windows,List.flatMap_cons,putTree,e,v,List.append_assoc]
  | disj f g ih jh =>
    obtain ⟨_,h,e⟩ := shift (Token.disj (k:=k) (p:=p) _) s a P
    obtain ⟨_,_,u,v⟩ := ih _ (s+1) _ _ h
    obtain ⟨_,_,d,g⟩ := jh r s _ _ u
    refine ⟨_,_,d,?_⟩
    rw [FlatSAT.windows,List.flatMap_cons,putTree,e,v,g]; simp only [List.flatMap_append,List.append_assoc]
  | «until» c f g ih jh =>
    obtain ⟨_,h,e⟩ := shift (Token.until (k:=k) (p:=p) c _) s a P
    obtain ⟨_,_,u,v⟩ := ih _ (s+1) _ _ h
    obtain ⟨_,_,d,g⟩ := jh r s _ _ u
    refine ⟨_,_,d,?_⟩
    rw [FlatSAT.windows,List.flatMap_cons,putTree,e,v,g]; simp only [List.flatMap_append,List.append_assoc]

end ATL.Complexity.Marker
