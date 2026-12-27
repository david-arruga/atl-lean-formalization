import ATL.Complexity.ImplicitRuleAccess

/-! Evaluate an ordered row against any computed target column. Both quantified blocks are used before the guard scan. -/
namespace ATL.Complexity.Implicit.Access
open Encoding Guarded ATSPromise ATSRetained.Family Implicit.Stream

variable {X : Type} {C : Context X} {k p q : X → Nat} {w : X → Word}
  {r : (x : X) → Guarded.Row (k x) (p x) (q x)}

variable {z y : X → Word} {c : (x : X) → Vector Bool (k x)}
  {goal : (x : X) → Vector Bool (q x)}

def resultBit {k p q : Nat} (r : Guarded.Row k p q) (c : Vector Bool k)
    (u : Vector Bool q) (z y : Word) :=
  u[(choose (active r c z y) r.program.fallback r.program.rules).val]

theorem value (a : Num C k) (t : Num C q)
    (hk : ∀ x, 0 < k x) (hq : ∀ x, 0 < q x)
    (d : Emit C (fun x => menusAt (r x) (w x))) (m : Emit C (fun x => (c x).toList))
    (l : Emit C z) (b : Emit C y) (g : Emit C (fun x => (goal x).toList)) :
    Bit C (fun x => resultBit (r x) (c x) (goal x) (z x) (y x)) := by
  have act := actionArray (r:=r) (c:=c) a d m l b
  let prog := fun x => (r x).program
  obtain ⟨n,h⟩ := unpack (a:=prog) (w:=w) (programAt (r:=r) d a)
  have f := defaultIndex (a:=prog) a t hk hq h n
  have o := bitAt (l:=goal) (i:=fun x => (prog x).fallback) g f
  obtain ⟨test,dst⟩ := ruleAt (C:=extend n) (a:=fun u => prog u.1) (i:=fun u => u.2)
    (lift n a) (lift n t) (fun u => hk u.1) (fun u => hq u.1) (lift n h) (index n)
  have dstBit := bitAt (C:=extend n) (l:=fun u => goal u.1)
    (i:=fun u => ((prog u.1).rules.get u.2).2) (lift n g) dst
  let v := fun x => active (r x) (c x) (z x) (y x)
  have hit := Evaluate.physical (C:=extend n) (v:=fun u => v u.1) (f:=fun u => ((prog u.1).rules.get u.2).1)
    (lift n a) (fun u => hk u.1) (lift n act) test
  exact Upper.resolve (r:=prog) (v:=v) (u:=fun x i => (goal x)[i.val]) n o hit dstBit

def column {q : Nat} (u : Fin q → Bool) : Vector Bool q := Vector.ofFn u

theorem emitColumn {u : (x : X) → Fin (q x) → Bool} (a : Num C q)
    (h : Bit (extend a) (fun t => u t.1 t.2)) :
    Emit C (fun x => (column (u x)).toList) := by
  have t := enumerate a (f:=fun x i => [u x i]) h
  have e (x : X) : (column (u x)).toList = (List.finRange (q x)).flatMap (fun i => [u x i]) := by
    have h (xs : List (Fin (q x))) : xs.flatMap (fun i => [u x i]) = xs.map (u x) := by
      induction xs <;> simp [ * ]
    rw [h]
    apply List.ext_getElem <;> simp [column]
  simpa only [e] using t

end ATL.Complexity.Implicit.Access
