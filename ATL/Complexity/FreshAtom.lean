import ATL.Complexity.FreshBranch

/-! Atom indices are still checked against the third unary field.
Boolean tags have no payload. -/
namespace ATL.Complexity.FreshAtom
open Encoding Block Skip Instructions DecisionLink DecisionSeq TapeReader FreshBranch FreshCode
variable (k : Nat) (p : Positive)

def atom (k p : Nat) : Parser k p :=
  fun w => (readIndex p w).map fun x => (.atom x.1,x.2)

theorem index_ok : Spec k p AtomReader.machine [false,false,false] (atom k p.val) 0 := by
  intro g w a u
  have x := AtomReader.reads TokenLeaf.dummy (count k) p (g ++ [false,false]) w
  have e : FieldGap.headers TokenLeaf.dummy (count k) p ++ (g ++ [false,false]) ++ [false] = u := by
    simp [u,a,front]
  dsimp only at x
  rw [e] at x
  have cap : AtomReader.cost (u ++ w).length ≤ 0 + cost (u ++ w).length := by
    apply Nat.le_trans _ (Nat.le_add_left ..)
    apply Nat.le_trans _ (Nat.le_add_left ..)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  cases h : readIndex p.val w with
  | none =>
    rw [show dropValue (index p.val) w = none by simp [dropValue,index,h]] at x
    obtain ⟨t,le,l,v,c⟩ := x
    simp only [atom,h,Option.map_none,Option.isSome_none]
    exact ⟨_,Nat.le_trans le cap,l,v,c,by simp⟩
  | some z =>
    obtain ⟨i,r⟩ := z
    rw [show dropValue (index p.val) w = some r by simp [dropValue,index,h]] at x
    obtain ⟨_,_,t,le,c⟩ := x
    simp only [atom,h,Option.map_some,Option.isSome_some]
    refine ⟨_,Nat.le_trans le cap,_,_,c,?_⟩
    rintro o y eq
    cases eq
    rw [(readIndex_iff ..).mp h]
    simp [u,put,wide,putIndex_length,List.append_assoc]
    omega

theorem plain (o : Op k p.val) (tag : Word) (h : ∀ w, put o w = tag ++ w)
    (e : ∀ w, put (wide o) w = tag ++ w) :
    Spec k p (stop 8 true) tag (fun w => some (o,w)) 0 := by
  intro g w a u
  refine ⟨0,Nat.zero_le _,_,_,stopped ..,?_⟩
  rintro _ _ eq
  cases eq
  simp [h,e,u,List.append_assoc]

theorem reject (tag : Word) :
    Spec k p (stop 8 false) tag (fun _ => none) 0 := by
  intro g w a u
  exact ⟨0,Nat.zero_le _,_,_,stopped ..,by simp⟩

end ATL.Complexity.FreshAtom
