import ATL.Complexity.FlatPrintMasks

/-! Serialize both unary dimensions and the complete prefix tree.
Changing parenthesization of addition preserves the indexed CNF stream. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

open ATSRetained.Family
variable {X : Type} {C : Context X} {d q b : X → Nat}

theorem emitOutput (p : Num C d) (r : Num C q) (t : Num C b)
    {i : (x : X) → Fin (d x+(q x+b x))} (s : Num C (fun x => (i x).val))
    {f : (x : X) → CNF.Form (d x+(q x+b x))} (g : FormOf C f) :
    Emit C (fun x => output (q x) (b x) (i x) (f x)) := by
  have k := plus r t
  have a := plus p k
  obtain ⟨u,v⟩ := emitLists p k s
  have h : Emit C (fun x => (mask (q x) (b x)).toList) := Implicit.Projection.mask k r
  have y := emitMatrix (q:=fun x => q x+b x) a s g
  have e := emitBoth u (emitBoth v (neg (emitNext h (neg y))))
  unfold output encodeFormula putFormula
  simp only [ATSPromise.Count.split]
  exact append k (append (letter C false) (append a (append (letter C false) e)))

theorem transport {m : X → Nat} (e : ∀ x, m x = d x+(q x+b x))
    {f : (x : X) → CNF.Form (m x)} (g : FormOf C f) :
    FormOf C (fun x => resized (e x) (f x)) := by
  have h : m = fun x => d x+(q x+b x) := funext e
  subst m
  exact g

theorem emitPrint {m : X → Nat} (p : Num C d) (r : Num C q) (a : Num C m)
    {f : (x : X) → CNF.Form (m x)} (g : FormOf C f)
    (h : ∀ x, d x+q x ≤ m x) (z : ∀ x, 0 < q x) :
    Emit C (fun x => print (d x) (q x) (f x) (h x) (z x)) := by
  have e : ∀ x, m x = d x+(q x+(m x-(d x+q x))) := fun x => by have := h x; omega
  exact emitOutput p r (sub a (plus p r)) (i:=fun x => ⟨0,by have := z x; omega⟩)
    (constant C 0) (transport (b:=fun x => m x-(d x+q x)) e g)

end ATL.Complexity.FlatSAT
