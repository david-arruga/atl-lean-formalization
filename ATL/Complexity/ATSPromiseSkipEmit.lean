import ATL.Complexity.ATSPromiseSkipRows

/-! Enter the three loops from computed ports. No count or width
is provided externally. Empty prefixes also have a bounded path. -/
namespace ATL.Complexity.ATSPromise.Skip
open Encoding Listed ATSStack ATSPrintIndex ATSRetained.Family
set_option maxHeartbeats 800000
variable {X : Type} {C : Context X} {r p k a q : X → Nat} {w u : X → Word}

def link : K → Option (Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit)
  | .src => some (.inl ())
  | .rows => some (.inr (.inl ()))
  | .labels => some (.inr (.inr (.inl ())))
  | .menus => some (.inr (.inr (.inr (.inl ()))))
  | .actions => some (.inr (.inr (.inr (.inr (.inl ())))))
  | .width => some (.inr (.inr (.inr (.inr (.inr ())))))
  | _ => none

theorem emit (s : Q) (h : Emit C (fun x => u x ++ w x)) (e : Num C r)
    (f : Num C p) (g : Num C k) (v : Num C a) (z : Num C (fun x => indexWidth (q x)))
    (path : ∀ x, ∃ y, (scanner s).Path
      (pos s (u x ++ w x) (r x) (p x) (k x) (a x) 0 (indexWidth (q x)) 0 0)
      (8*(u x).length+4) y ∧ y.control = .done ∧ y.stacks .src = w x) :
    Emit C w := by
  apply (h.pair (e.pair (f.pair (g.pair (v.pair z))))).pass (scanner s) link .src 8 1
  intro x l fit
  obtain ⟨y,t,d,b⟩ := path x
  have m : (u x ++ w x).length ≤ l := fit (.inl ())
  rw [List.length_append] at m
  rw [Nat.pow_one]
  refine ⟨y,?_,by rw [d]; rfl,b⟩
  refine Program.Path.mono (t:=8*(u x).length+4) ?_ (by omega)
  refine Eq.mp ?_ t
  congr 1
  unfold Program.enter pos
  congr 1
  funext i
  cases i <;> rfl

theorem rowPrefix {xs : (x : X) → List (Listed.Row (k x) (p x) (q x))}
    (hp : ∀ x, 0 < p x) (h : Emit C (fun x => lines (hp x) (xs x) ++ w x))
    (e : Num C (fun x => (xs x).length)) (f : Num C p) (g : Num C k)
    (z : Num C (fun x => indexWidth (q x))) : Emit C w := by
  apply emit .rows h e f g (constant C 0) z
  intro x
  exact ⟨_,(rows (hp x) (xs x) (w x)).mono (by omega),rfl,rfl⟩

theorem menuPrefix {xs : (x : X) → List (Wire.Menu (q x))}
    (h : Emit C (fun x => choices (xs x) ++ w x))
    (e : Num C (fun x => (xs x).length)) (z : Num C (fun x => indexWidth (q x))) :
    Emit C w := by
  apply emit .menus h (constant C 0) (constant C 0) e (constant C 0) z
  intro x
  have t := menus .menus (xs x) (w x) 0 0 0
  have f : (scanner .menus).Path (pos .rows (w x) 0 0 (0+(xs x).length) 0 0 (indexWidth (q x)) 0 0)
      1 (pos .done (w x) 0 0 (0+(xs x).length) 0 0 (indexWidth (q x)) 0 0) := .step rfl
  exact ⟨_,(t.trans f).mono (by omega),rfl,rfl⟩

theorem actionPrefix {xs : (x : X) → List (List (Fin (q x)))}
    (h : Emit C (fun x => proposals (xs x) ++ w x))
    (e : Num C (fun x => (xs x).length)) (z : Num C (fun x => indexWidth (q x))) :
    Emit C w := by
  apply emit .actions h (constant C 0) (constant C 0) (constant C 0) e z
  intro x
  have t := actions .actions (xs x) (w x) 0 0 0 0
  have f := menus (q:=q x) .actions [] (w x) 0 0 0
  have g : (scanner .actions).Path (pos .rows (w x) 0 0 0 0 0 (indexWidth (q x)) 0 0)
      1 (pos .done (w x) 0 0 0 0 0 (indexWidth (q x)) 0 0) := .step rfl
  exact ⟨_,((t.trans f).trans g).mono (by simp [choices]; omega),rfl,rfl⟩

end ATL.Complexity.ATSPromise.Skip
