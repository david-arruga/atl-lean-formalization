import ATL.Complexity.ImplicitColumns

/-! Compute every selected action from the two raw guesses. Illegal witness positions select zero. -/
namespace ATL.Complexity.Implicit.Access
open Encoding Guarded ATSPromise ATSRetained.Family Implicit.Stream

open Listed.Certificate

theorem packed {k : Nat} (v : Fin k → Nat) :
    Evaluate.assignment v = (List.finRange k).flatMap (fun i => ATSPrintIndex.unary (v i) ++ [false]) := by
  have e (xs : List Nat) : bits xs = xs.flatMap (fun n => ATSPrintIndex.unary n ++ [false]) := by
    induction xs <;> simp [bits, *] <;> rfl
  rw [Evaluate.assignment,e,pack,List.flatMap_map]

variable {X : Type} {C : Context X} {k p q : X → Nat} {w : X → Word}
  {r : (x : X) → Guarded.Row (k x) (p x) (q x)}
variable {z y : X → Word} {c : (x : X) → Vector Bool (k x)}

def active {k p q : Nat} (r : Guarded.Row k p q) (c : Vector Bool k) (z y : Word) :=
  values (merge (fun i => c[i.val]) (profile r.menus z) (profile r.menus y))

theorem selected {i : (x : X) → Fin (k x)}
    (d : Emit C (fun x => menusAt (r x) (w x))) (m : Emit C (fun x => (c x).toList))
    (l : Emit C z) (b : Emit C y) (a : Num C (fun x => (i x).val)) :
    Num C (fun x => active (r x) (c x) (z x) (y x) (i x)) := by
  have t := menuAt (r:=r) (i:=i) d a
  have g := bitAt (l:=c) (i:=i) m a
  have u := Upper.position (d:=fun x => (r x).menus) (i:=i) l a t
  have v := Upper.position (d:=fun x => (r x).menus) (i:=i) b a t
  have e (x : X) : active (r x) (c x) (z x) (y x) (i x) =
      if (c x)[(i x).val] then (profile (r x).menus (z x) (i x)).val
      else (profile (r x).menus (y x) (i x)).val := by
    cases t : (c x)[(i x).val] <;> simp [active,values,merge,t]
  simp only [e]
  exact select g u v

theorem actionArray (a : Num C k)
    (d : Emit C (fun x => menusAt (r x) (w x))) (m : Emit C (fun x => (c x).toList))
    (l : Emit C z) (b : Emit C y) :
    Emit C (fun x => Evaluate.assignment (active (r x) (c x) (z x) (y x))) := by
  simp only [packed]
  apply enumerate a (f:=fun x i => ATSPrintIndex.unary (active (r x) (c x) (z x) (y x) i) ++ [false])
  have t := selected (r:=fun u => r u.1) (c:=fun u => c u.1) (i:=fun u => u.2)
    (lift a d) (lift a m) (lift a l) (lift a b) (index a)
  exact append t (letter _ false)

end ATL.Complexity.Implicit.Access
