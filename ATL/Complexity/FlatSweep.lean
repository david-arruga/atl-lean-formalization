import ATL.Complexity.FlatVisit

/-! Concatenate prefix scans across unary and binary nodes, including a nonempty right sibling. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {k p : Nat}
open ATSPromise.Syntax

theorem consume (f : Tree k p) (r : Word) (s N : Nat) (t : Nat → Nat)
    (a : clocked (putTree f r) N t) (P : Word → Prop) :
    ∃ n b, clocked r n b ∧ (sweep k p (s+1) (putTree f r) N t P ↔ visit P f r ∧ sweep k p s r n b P) := by
  induction f generalizing r s N t with
  | atom i =>
    obtain ⟨b,h,e⟩ := shiftSweep (Token.atom (k:=k) i r) s a P
    exact ⟨_,_,h,e⟩
  | neg f ih =>
    obtain ⟨_,h,e⟩ := shiftSweep (Token.neg (k:=k) (p:=p) _) s a P
    obtain ⟨_,_,u,v⟩ := ih _ s _ _ h
    refine ⟨_,_,u,?_⟩
    rw [visit,putTree,e,v,and_assoc]
  | next c f ih =>
    obtain ⟨_,h,e⟩ := shiftSweep (Token.next (k:=k) (p:=p) c _) s a P
    obtain ⟨_,_,u,v⟩ := ih _ s _ _ h
    refine ⟨_,_,u,?_⟩
    rw [visit,putTree,e,v,and_assoc]
  | always c f ih =>
    obtain ⟨_,h,e⟩ := shiftSweep (Token.always (k:=k) (p:=p) c _) s a P
    obtain ⟨_,_,u,v⟩ := ih _ s _ _ h
    refine ⟨_,_,u,?_⟩
    rw [visit,putTree,e,v,and_assoc]
  | disj f g ih jh =>
    obtain ⟨_,h,e⟩ := shiftSweep (Token.disj (k:=k) (p:=p) _) s a P
    obtain ⟨_,_,u,v⟩ := ih _ (s+1) _ _ h
    obtain ⟨_,_,d,g⟩ := jh r s _ _ u
    refine ⟨_,_,d,?_⟩
    rw [visit,putTree,e,v,g]; simp only [and_assoc]
  | «until» c f g ih jh =>
    obtain ⟨_,h,e⟩ := shiftSweep (Token.until (k:=k) (p:=p) c _) s a P
    obtain ⟨_,_,u,v⟩ := ih _ (s+1) _ _ h
    obtain ⟨_,_,d,g⟩ := jh r s _ _ u
    refine ⟨_,_,d,?_⟩
    rw [visit,putTree,e,v,g]; simp only [and_assoc]

end ATL.Complexity.FlatSAT
