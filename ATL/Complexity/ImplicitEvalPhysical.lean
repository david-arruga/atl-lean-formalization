import ATL.Complexity.ImplicitEvalPrepared

/-! Generate and execute the whole code from a guard prefix and the indexed action data. -/
namespace ATL.Complexity.Implicit.Evaluate
open Encoding Guarded

open ATSRetained.Family
variable {X : Type} {C : Context X} {k : X → Nat} {w : X → Word}
  {v : (x : X) → Fin (k x) → Nat} {f : (x : X) → Guard (k x)}

theorem emptyBit (g : Emit C w) : Bit C (fun x => (w x).isEmpty) := by
  have t := ATSRetained.Family.lookup g (constant C 0) Option.isNone
  have e (u : Word) : u[0]?.isNone = u.isEmpty := by cases u <;> rfl
  simpa only [e] using t

theorem emitTrace (a : Num C k) (p : ∀ x, 0 < k x) (h : Emit C w)
    (b : Emit C (fun x => assignment (v x))) :
    Emit C (fun x => trace (v x) 1 (w x) (fun _ => 2*(w x).length+1) (w x).length) := by
  have e (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  simp only [trace,← e,List.flatMap_map]
  have n := size h
  apply enumerate n (f:=fun x i => block (v x) 1 (w x) (2*(w x).length+1) i.val)
  have g (j : ATSPromise.Syntax.K) := Reader.port j (lift n a) (fun u => p u.1) (lift n h) (index n)
  exact branch (emptyBit (g .slots)) (fixed _ [])
    (emitPiece (lift n a) (fun u => p u.1) (lift n b) (g .src))

theorem physical (a : Num C k) (p : ∀ x, 0 < k x)
    (b : Emit C (fun x => assignment (v x)))
    (h : Emit C (fun x => Wire.put (f x) (w x))) :
    Bit C (fun x => (f x).eval (v x)) := by
  apply compute (v:=v) (f:=f)
  have g := emitTrace (v:=v) a p h b
  simpa only [prepared] using g

end ATL.Complexity.Implicit.Evaluate
