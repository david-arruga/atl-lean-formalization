import ATL.Complexity.FreshAtom

/-! Insert first, then count the enlarged width. This also consumes
exactly one bit when the original player count is zero. -/
namespace ATL.Complexity.FreshMask
open Encoding Block Skip Instructions DecisionLink DecisionSeq TapeReader FreshBranch FreshCode
variable (k : Nat) (p : Positive)

abbrev machine := follow FreshInsert.machine TokenLeaf.maskTM

def parse (make : Vector Bool k → Op k p.val) : Parser k p.val :=
  fun w => (readMask k w).map fun x => (make x.1,x.2)

theorem agree (w : Word) :
    RowScan.mask (k+1) (false :: w) = (readMask k w).map Prod.snd := by
  simp [RowScan.mask,readMask]
  split <;> simp_all <;> omega

theorem mask (make : Vector Bool k → Op k p.val) (tag : Word)
    (h : ∀ v w, put (make v) w = tag ++ (v.toList ++ w))
    (e : ∀ v w, put (wide (make v)) w = tag ++ (false :: (v.toList ++ w))) :
    Spec k p machine tag (parse k p make) 0 := by
  intro g w a u
  have x := WideRow.lift (RowFields.mask TokenLeaf.dummy (count k)
    (positive.bits p ++ (g ++ tag)) (false :: w))
  have eq : positive.bits TokenLeaf.dummy ++
      (positive.bits (count k) ++ (positive.bits p ++ (g ++ tag))) = u := by
    simp [u,a,front,FieldGap.headers,GameHeaders.bits]
  rw [eq,show (count k).val = k+1 from rfl,agree] at x
  have cap : 2*w.length+2+1 + RowFields.delay (u ++ false :: w).length ≤
      0 + cost (u ++ w).length := by
    rw [Nat.zero_add,cost]
    apply Nat.add_le_add
    · simp only [List.length_append]; omega
    · apply Nat.mul_le_mul (by decide)
      rw [show (u ++ false :: w).length = (u ++ w).length+1 by simp [Nat.add_assoc]]
      exact Nat.pow_le_pow_right (by omega) (by decide)
  have ins := FreshInsert.run u w
  cases b : readMask k w with
  | none =>
    rw [b,Option.map_none] at x
    obtain ⟨t,le,l,v,c⟩ := x
    simp only [parse,b,Option.map_none,Option.isSome_none]
    exact ⟨_,Nat.le_trans (Nat.add_le_add_left le _) cap,l,v,pass ins c,by simp⟩
  | some z =>
    obtain ⟨v,r⟩ := z
    rw [b,Option.map_some] at x
    obtain ⟨_,_,t,le,c⟩ := x
    simp only [parse,b,Option.map_some,Option.isSome_some]
    refine ⟨_,Nat.le_trans (Nat.add_le_add_left le _) cap,_,_,pass ins c,?_⟩
    rintro o y same
    cases same
    rw [(readMask_iff ..).mp b]
    simp [u,h,e,List.append_assoc]
    omega

end ATL.Complexity.FreshMask
