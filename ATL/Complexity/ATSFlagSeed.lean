import ATL.Complexity.ATSFlagFact

/-! Initial symbols are read from the actual prefix, selected by
the witness slot, or blank. Witnesses are never enumerated. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding Circular ATSVerifier ClaimGame
open ATSPrintIndex (unary)
variable {X : Type} {C : Context X} {H p : X → Nat} {n a : Nat} {w : X → Word}
  (M : Machine n a)

theorem header (h : Emit C w) : Emit C (fun x => prefixOf (w x)) := by
  have eq (m : Nat) (u : Word) : putHeader m u = unary m ++ false :: u := by
    induction m with
    | zero => rfl
    | succ m ih => rw [putHeader,ih]; rfl
  simp only [prefixOf,eq]
  exact append (size h) (append (letter C false) h)

def symbolCode (M : Machine n a) (first : Bool) (x : Symbol a) :=
  ((cells n a).encode ⟨x,if first then some M.start else none⟩).val

theorem seedSymbol {i : X → Nat} (u : Num C i) (z : Num C p) (e : Emit C w)
    (b first : Bool) :
    Num C (fun x => symbolCode M first
      (if h : i x < (w x).length then .input ((w x).get ⟨i x,h⟩)
       else if i x < (w x).length+p x then .input b else .blank)) := by
  let code := fun v => symbolCode M first (.input v)
  have read := lookup e u (fun o => o.getD false)
  have a := select read (constant C (code true)) (constant C (code false))
  have g := select (lt u (plus (size e) z)) (constant C (code b))
    (constant C (symbolCode M first .blank))
  have r := select (lt u (size e)) a g
  refine Eq.mp (congrArg (Num C) ?_) r
  funext x
  by_cases h : i x < (w x).length
  · rw [dif_pos h]
    simp only [h,decide_true,↓reduceIte,List.getElem?_eq_getElem,Option.getD_some,List.get_eq_getElem]
    cases (w x)[i x]'h <;> rfl
  · rw [dif_neg h]
    simp only [h,decide_false,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq]
    split <;> rfl

theorem seedNum {i : (x : X) → Index (H x)}
    (u : Num C (fun x => (i x).val)) (z : Num C p) (e : Emit C w) (b : Bool) :
    Num C (fun x => ((cells n a).encode (seed M (p x) (w x) (i x) b)).val) := by
  have r := select (equal u (constant C 0)) (seedSymbol M u z e b true)
    (seedSymbol M u z e b false)
  refine Eq.mp (congrArg (Num C) ?_) r
  funext x
  simp only [seed,beq_iff_eq,symbolCode,List.get_eq_getElem]
  split <;> rfl

theorem initialClause (h : Num C H) (z : Num C p) (e : Emit C w)
    (b : Bool) {i : (x : X) → Index (H x)} (u : Num C (fun x => (i x).val)) :
    ClauseOf C (m:=fun x => ATSVerifier.count n a (H x) (p x))
      (fun x => startClause M (p x) (w x) b (i x)) := by
  apply twoLits (l:=fun x => (witness n a (H x) (slot (p x) (w x) (i x)),!b))
    (r:=fun x => (fact (p x) 0 (i x) (seed M (p x) (w x) (i x) b),true))
  · exact atom_emit (minimum z (sub u (size e))) (letter C (!b))
  · exact atom_emit (factNum h z (t:=fun _ => 0) (i:=i)
      (cell:=fun x => seed M (p x) (w x) (i x) b) (constant C 0) u
      (seedNum M (i:=i) u z e b)) (letter C true)

end ATL.Complexity.ATSRetained.Family
