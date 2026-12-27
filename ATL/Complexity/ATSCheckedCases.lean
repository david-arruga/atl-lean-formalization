import ATL.Complexity.ATSCheckedLanguage

/-! Case analysis for physical tests. Restriction changes only
the indexing family. No evidence is supplied in the input bank.
The sampler bounds both branches even on inputs outside their domain. -/
namespace ATL.Complexity.ATSPromise
open Encoding ATSStack ATSRetained.Family
variable {X Y I : Type} {C : Context X} {p q : X → Prop}

def pull (C : Context X) (f : Y → X) : Context Y where
  size y := C.size (f y)
  Port := C.Port
  data y := C.data (f y)
  bound := by
    obtain ⟨d,h⟩ := C.bound
    exact ⟨d,fun y => h (f y)⟩

theorem reindex (f : Y → X) {b : X → Stacks I Bool} (h : Bank C b) :
    Bank (pull C f) (fun y => b (f y)) := by
  obtain ⟨R,T,r,t,P,l,o,d,g⟩ := h
  exact ⟨R,T,r,t,P,l,o,d,fun y => g (f y)⟩

theorem power {n : X → Nat} (a : Num C n) (d : Nat) :
    Num C (fun x => (n x)^d) := by
  induction d with
  | zero => simp only [Nat.pow_zero]; exact constant C 1
  | succ d ih => simp only [Nat.pow_succ]; exact product ih a

abbrev restrict (C : Context X) (p : X → Prop) := pull C (Subtype.val (p:=p))

theorem guarded (clock : Num C C.size) (h : Test C p)
    (t : Test (restrict C p) (fun y => q y.val)) : Test C (fun x => p x ∧ q x) := by
  obtain ⟨b,⟨R,K,r,k,P,l,o,d,g⟩,s⟩ := t
  have a := power (plus clock (constant C 2)) d
  let v (x : X) := P.runFrom (P.enter l (C.data x)) ((C.size x+2)^d)
  let u (x : X) := Program.route o [] (v x).stacks ()
  have e : Emit C u := by
    unfold u Program.route
    cases j : o () with
    | none => exact fixed C []
    | some i =>
      have c := readBank C l
      have m := Sample.run P some i c a
      exact m
  apply (h.both (Guess.eqTest e (fixed C [true]))).iff
  intro x
  by_cases f : p x
  · let y : Subtype p := ⟨x,f⟩
    obtain ⟨z,m,ok,eq⟩ := g y
    have j : v x = z := P.stable m ok (Nat.le_refl _)
    have i : u x = [b y] := by unfold u; rw [j]; exact congrFun eq ()
    simp only [f,true_and,i,List.cons.injEq,and_true]
    exact s y
  · simp [f]

theorem casesOnTest (clock : Num C C.size) (h : Test C p)
    (a : Test (restrict C p) (fun y => q y.val))
    (b : Test (restrict C (fun x => ¬p x)) (fun y => q y.val)) : Test C q := by
  apply ((guarded clock h (q:=q) a).either (guarded clock h.neg (q:=q) b)).iff
  intro x
  by_cases e : p x <;> simp [e]

end ATL.Complexity.ATSPromise
