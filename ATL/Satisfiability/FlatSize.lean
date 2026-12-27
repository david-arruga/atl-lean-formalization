import ATL.Satisfiability.FlatExtract

/-! Exact syntax-tree cost in the original connectives. The matrix appears once. This measure charges a coalition as one annotation. -/
namespace ATL.Flat
open Formula
variable {k n : Nat} {S : Type}
theorem listSize {A P I : Type} (a : P) (f : I → Formula A P) (xs : List I) (d : Nat)
    (e : ∀ i, (f i).nodeCount = d) :
    (conjunction a (xs.map f)).nodeCount = xs.length * (d+4) + 4 := by
  induction xs with
  | nil => simp [conjunction,truth,nodeCount]
  | cons i xs ih =>
    change (conj (f i) (conjunction a (xs.map f))).nodeCount = _
    simp only [conj,nodeCount,e,ih,List.length_cons,Nat.succ_mul]
    omega

theorem size (U : Fin k → Prop) (B : Form n k) :
    (reduce U B).nodeCount = B.nodeCount + 10*n + 13*k + 19 := by
  have x := listSize B.baseAtom (outer k) (List.finRange n) 6 (fun _ => rfl)
  have y := listSize B.baseAtom (own n) (List.finRange k) 9 (fun _ => rfl)
  simp only [reduce,conj,nodeCount,x,y,List.length_finRange]
  omega

end ATL.Flat
