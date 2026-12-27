import ATL.Complexity.ImplicitChallengeProgram

/-! Emit every row with its full menu directory. The root index is clipped only in the unused branch. -/
namespace ATL.Complexity.Implicit.Hard
open Encoding Guarded ATSClauses

variable {m p l : Nat}

open ATSRetained.Family
variable {X : Type} {C : Context X} {d q : X → Nat}

def candidate (z : 0 < p) (t : Node p) : Fin p :=
  if e : t.val < p then ⟨t.val,e⟩ else ⟨0,z⟩

def dest (t : Node p) : Node p := ⟨t.val-p,by omega⟩

def printRow (h : p+p ≤ m) (f : CNF.Form m) (t : Node p) :=
  (Wire.row (m+1) 3 (p+p+2) (by decide)).bits (row h f t)

theorem rowBits (h : p+p ≤ m) (f : CNF.Form m) (z : 0 < p) (t : Node p) :
    printRow h f t =
      if t.val < p then [false,false,true] ++ (menuWord m p ++
        (Wire.program (m+1) (p+p+2)).bits (program h f (candidate z t)))
      else if t.val < p+p then [false,true,false] ++ (menuWord m p ++ ([false] ++ putIndex (dest t) []))
      else [t.val == p+p,false,false] ++ (menuWord m p ++ ([false] ++ putIndex t [])) := by
  unfold printRow row candidate
  split
  · rfl
  · split <;> rfl

theorem emitRows (a : Num C d) (b : Num C q) (h : ∀ x, q x+q x ≤ d x)
    (z : ∀ x, 0 < q x) {f : (x : X) → CNF.Form (d x)} (g : FormOf C f)
    {t : (x : X) → Node (q x)} (s : Num C (fun x => (t x).val)) :
    Emit C (fun x => printRow (h x) (f x) (t x)) := by
  have c : Num C (fun x => (candidate (z x) (t x)).val) := by
    have e (x : X) : ATSPrintIndex.unary (candidate (z x) (t x)).val =
        if decide ((t x).val < q x) then ATSPrintIndex.unary (t x).val else ATSPrintIndex.unary 0 := by
      unfold candidate
      split <;> simp [*]
    simp only [Num,e]
    exact branch (lt s b) s (constant C 0)
  have k := plus (plus b b) (constant C 2)
  have u := emitMenus a b
  have r := append (fixed C [false,false,true])
    (append u (emitProgram a b h (r:=fun x => candidate (z x) (t x)) c g))
  have n := append (fixed C [false,true,false]) (append u (append (letter C false)
    (ATSPromise.Address.emit (i:=fun x => dest (t x)) k (sub s b))))
  have e : Bit C (fun x => (t x).val == q x+q x) := by
    exact equal s (plus b b)
  have w := append (append e (fixed C [false,false])) (append u (append (letter C false)
    (ATSPromise.Address.emit (i:=t) k s)))
  simp only [rowBits _ _ (z _)]
  simpa only [decide_eq_true_eq,List.cons_append,List.nil_append] using branch (lt s b) r (branch (lt s (plus b b)) n w)

end ATL.Complexity.Implicit.Hard
