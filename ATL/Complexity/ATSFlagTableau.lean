import ATL.Complexity.ATSFlagTransition

/-! The two initialization blocks, transition block and final block
use the original numbering order and contain the original literals. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding Circular ATSVerifier ClaimGame
open ATSPrintIndex (unary)
variable {X : Type} {C : Context X} {H p m d : X → Nat} {n a : Nat} {w : X → Word}
  (M : Machine n a)

theorem finalAt (h : Num C H) (z : Num C p)
    {j : (x : X) → Fin (width (H x)*cellCount n a)} (v : Num C (fun x => (j x).val)) :
    ClauseOf C (m:=fun x => ATSVerifier.count n a (H x) (p x))
      (fun x => finalClause M (p x) ((finalCodes n a (H x)).decode (j x))) := by
  have pos : 0 < cellCount n a := Nat.mul_pos (by omega) (by omega)
  let r := fun x => (finalCodes n a (H x)).decode (j x)
  let k := fun x => (⟨(j x).val % cellCount n a,Nat.mod_lt _ pos⟩ : Fin (cellCount n a))
  have u := quotient v (constant C (cellCount n a)) (fun _ => pos)
  have f := remainder v (constant C (cellCount n a)) (fun _ => pos)
  have b := finite (i:=k) f (fun i => [good M ((cells n a).decode i)])
  have t := factNum h z (t:=fun x => Fin.last (H x)) (i:=fun x => (r x).1)
    (cell:=fun x => (r x).2) h u
    (finite (i:=k) f (fun i => unary ((cells n a).encode ((cells n a).decode i)).val))
  unfold ClauseOf VectorOf
  simp only [finalClause,Access.sequence,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact append (frame (atom_emit t (letter C false))) (frame (atom_emit t b))

theorem blockOf (h : Num C d) {f : (x : X) → Fin (d x) → List (ATSClauses.CNF.Lit (m x))}
    (u : ClauseOf (extend h) (m:=fun t => m t.1) (fun t => f t.1 t.2)) :
    FormOf C (m:=m) (fun x => (List.finRange (d x)).map (f x)) := by
  unfold FormOf VectorOf
  simp only [Access.sequence,List.flatMap_map]
  exact enumerate h (f:=fun x i => ATSFlagScan.flags (Access.sequence lit (f x i))) (frame u)

theorem formulaOf (h : Num C H) (z : Num C p) (e : Emit C w) :
    FormOf C (m:=fun x => ATSVerifier.count n a (H x) (p x))
      (fun x => formula M (H x) (p x) (w x)) := by
  let m := fun x => ATSVerifier.count n a (H x) (p x)
  have init (b : Bool) := blockOf (m:=m) (widthNum h)
    (f:=fun x (i : Index (H x)) => startClause M (p x) (prefixOf (w x)) b i)
    (initialClause M (C:=extend (widthNum h)) (H:=fun t => H t.1) (p:=fun t => p t.1)
      (w:=fun t => prefixOf (w t.1)) (lift (widthNum h) h) (lift (widthNum h) z) (lift (widthNum h) (header e)) b
      (i:=fun t => t.2) (index (widthNum h)))
  have steps : Num C (fun x => challenges n a (H x)) :=
    product h (product (widthNum h) (constant C _))
  have upd := blockOf (m:=m) steps
    (f:=fun x i => stepClause M (p x) ((stepCodes n a (H x)).decode i))
    (stepAt M (C:=extend steps) (H:=fun t => H t.1) (p:=fun t => p t.1)
      (lift steps h) (lift steps z) (j:=fun t => t.2) (index steps))
  have last := product (widthNum h) (constant C (cellCount n a))
  have endRows := blockOf (m:=m) last
    (f:=fun x i => finalClause M (p x) ((finalCodes n a (H x)).decode i))
    (finalAt M (C:=extend last) (H:=fun t => H t.1) (p:=fun t => p t.1)
      (lift last h) (lift last z) (j:=fun t => t.2) (index last))
  unfold FormOf VectorOf
  simp only [formula,tableau,seq_append]
  exact append (init false) (append (init true) (append upd endRows))

end ATL.Complexity.ATSRetained.Family
