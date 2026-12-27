import ATL.Complexity.FlatPrintMatrix

/-! Charge each position in a mask, including repeated singleton
and empty masks in the polarity tests. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {p r t m k : Nat}
open ATSRetained.Family
variable {X : Type} {C : Context X} {d q b : X → Nat}

theorem vectorBits (a : Num C d) {f : (x : X) → Fin (d x) → Bool}
    (b : Bit (ATSRetained.Family.extend a) (fun u => f u.1 u.2)) :
    Emit C (fun x => (Vector.ofFn (f x)).toList) := by
  have e (x : X) : (Vector.ofFn (f x)).toList =
      (List.finRange (d x)).flatMap (fun i => [f x i]) := by
    have g (xs : List (Fin (d x))) : xs.flatMap (fun i => [f x i]) = xs.map (f x) := by
      induction xs <;> simp [*]
    rw [g,Vector.toList_ofFn]
    apply List.ext_getElem <;> simp
  simp only [e]
  exact enumerate a (f:=fun x i => [f x i]) b

theorem emitOuter (p : Num C d) (k : Num C q)
    {i : (x : X) → Fin (d x)} (s : Num C (fun x => (i x).val)) :
    Emit C (fun x => tree (outer (q x) (i x))) := by
  have a := emitAtom (q:=q) (i:=fun x => (i x).castAdd (q x)) (plus p k) s
  have b := vectorBits k (f:=fun _ _ => false) (letter _ false)
  exact emitDisj (emitNext b a) (emitNext b (neg a))

theorem emitOwn (p : Num C d) (k : Num C q)
    {i : (x : X) → Fin (q x)} (s : Num C (fun x => (i x).val)) :
    Emit C (fun x => tree (own (d x) (i x))) := by
  have a := emitAtom (q:=q) (i:=fun x => Fin.natAdd (d x) (i x)) (plus p k) (plus p s)
  have e : Bit (ATSRetained.Family.extend k) (fun u => u.2 == i u.1) := by
    have h : (fun u : (x : X) × Fin (q x) => u.2 == i u.1) =
        (fun u => u.2.val == (i u.1).val) := by
      funext u
      apply Bool.eq_iff_iff.mpr
      simp [Fin.ext_iff]
    rw [h]
    exact equal (index k) (lift k s)
  have b := vectorBits k (f:=fun x j => j == i x) e
  exact emitBoth (emitNext b a) (emitNext b (neg a))

theorem emitLists (p : Num C d) (k : Num C q) {i : (x : X) → Fin (d x+q x)}
    (s : Num C (fun x => (i x).val)) :
    Emit C (fun x => tree (allOf (i x) ((List.finRange (d x)).map (outer (q x))))) ∧
    Emit C (fun x => tree (allOf (i x) ((List.finRange (q x)).map (own (d x))))) := by
  have h := emitTop (q:=q) (plus p k) s
  simp only [all_bits]
  exact ⟨append (enumerate p (f:=fun x j => part (outer (q x) j))
    (emitPart (emitOuter (lift p p) (lift p k) (i:=fun u => u.2) (index p)))) h,
    append (enumerate k (f:=fun x j => part (own (d x) j))
    (emitPart (emitOwn (lift k p) (lift k k) (i:=fun u => u.2) (index k)))) h⟩

end ATL.Complexity.FlatSAT
