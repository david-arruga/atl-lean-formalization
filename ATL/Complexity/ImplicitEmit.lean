import ATL.Complexity.ImplicitPrint
import ATL.Complexity.ATSPromiseCount

/-! The two rows reuse identical guard code and identical menu
sizes. Neither the coalition nor either row is supplied separately. -/
namespace ATL.Complexity.Implicit.Projection
open Encoding ATSClauses ATSRetained.Family
variable {X : Type} {C : Context X} {d p : X → Nat} {f : (x : X) → CNF.Form (d x)}

theorem mask (a : Num C d) (b : Num C p) :
    Emit C (fun x => (Vector.ofFn (first (p x) (d x))).toList) := by
  have g := enumerate a (f:=fun x i => [first (p x) (d x) i]) (lt (index a) (lift a b))
  have e (k m : Nat) : (Vector.ofFn (first k m)).toList =
      (List.finRange m).flatMap (fun i => [first k m i]) := by
    have u (l : List (Fin m)) : l.flatMap (fun i => [first k m i]) = l.map (first k m) := by
      induction l <;> simp [ *]
    rw [u,Vector.toList_ofFn]
    apply List.ext_getElem <;> simp
  simpa only [e] using g

theorem emitRow (a : Num C d) (h : FormOf C f) (t : Fin 2) :
    Emit C (fun x => (Wire.row (d x) 1 2 (by decide)).bits (Boolean.row (reject (f x)) t)) := by
  have u := enumerate a (f:=fun _ _ => [true,true,false])
    (ATSRetained.Family.fixed _ [true,true,false])
  have v := emitGuard a h
  change Emit C (fun x => [Boolean.target t] ++
    (((List.finRange (d x)).flatMap (fun _ => [true,true,false])) ++
    (([true,false] ++ ((Wire.put (Boolean.guard (reject (f x))) [] ++ [true]) ++ [])) ++ [false])))
  exact append (letter C _) (append u
    (append (append (ATSRetained.Family.fixed C _)
      (append (append v (letter C true)) (ATSRetained.Family.fixed C []))) (letter C false)))

theorem emitAll (a : Num C d) (b : Num C p) (h : FormOf C f) (pos : ∀ x, 0 < d x) :
    Emit C (fun x => Wire.printQuery (first (p x) (d x)) (reject (f x)) (pos x)) := by
  let row := fun x t => (Wire.row (d x) 1 2 (by decide)).bits (Boolean.row (reject (f x)) t)
  change Emit C (fun x =>
    (putHeader (d x) [] ++ ([true,false] ++ ([true,true,false] ++
      ([false] ++ (row x 0 ++ (row x 1 ++ [])))))) ++
    ([false,true,true] ++ ((Vector.ofFn (first (p x) (d x))).toList ++ [false,false,false,false])))
  simp only [ATSPromise.Count.split,List.append_nil]
  have r := append (emitRow a h 0) (emitRow a h 1)
  have t := append (ATSRetained.Family.fixed C [false,true,true])
    (append (mask a b) (ATSRetained.Family.fixed C [false,false,false,false]))
  exact append (append (append a (letter C false)) (append (ATSRetained.Family.fixed C [true,false])
    (append (ATSRetained.Family.fixed C [true,true,false]) (append (letter C false) r)))) t

end ATL.Complexity.Implicit.Projection
