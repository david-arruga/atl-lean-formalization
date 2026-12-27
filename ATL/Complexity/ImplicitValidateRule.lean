import ATL.Complexity.ImplicitStreamJump

/-! Test a guard, its target and then all ordered pairs at independently sampled boundaries. -/
namespace ATL.Complexity.Implicit.Validate
open Encoding Listed ATSPromise ATSRetained.Family Implicit.Stream
open ATSPromise.Checked

theorem checkRule (k q : Nat) (w : Word) :
    Accept (rule k q) w ↔
      ((Wire.field k).run w).1.isSome = true ∧
      (Destination.result q (Reader.after k w)).isSome = true := by
  rw [success,Destination.result,success]
  exact pair _ _ Reader.suffix_bits w

def fallback (k q : Nat) (w : Word) :=
  pastRules k q (Count.amount w) (Count.rest w)

theorem rulesSuffix {k q : Nat} (xs : Guarded.Rules k q) (w : Word) :
    fallback k q ((rule k q).list.bits xs ++ w) = w := by
  rw [Skip.form]
  obtain ⟨a,b⟩ := Count.fields (readHeader_putHeader xs.length (xs.flatMap (rule k q).bits ++ w))
  rw [fallback,a,b]
  exact ruleBoundary k q xs w

theorem programIff (k q : Nat) (w : Word) :
    Accept (Wire.program k q) w ↔
      ((readHeader w).isSome = true ∧ ∀ i : Fin (Count.amount w),
        Accept (rule k q) (pastRules k q i.val (Count.rest w))) ∧
      (Destination.result q (fallback k q w)).isSome = true := by
  rw [← every _ (ruleBoundary k q),← Checked.list,Destination.result,success,
    ← pair _ _ rulesSuffix]
  constructor
  · rintro ⟨x,r,e⟩
    exact ⟨(x.rules,x.fallback),r,e⟩
  · rintro ⟨⟨xs,t⟩,r,e⟩
    exact ⟨⟨xs,t⟩,r,e⟩

variable {X : Type} {C : Context X} {k p q : X → Nat} {w : X → Word}

theorem checkedRule (a : Num C k) (c : Num C q)
    (hk : ∀ x, 0 < k x) (hq : ∀ x, 0 < q x) (h : Emit C w) :
    Test C (fun x => Accept (rule (k x) (q x)) (w x)) := by
  simp only [checkRule]
  obtain ⟨b,t⟩ := Reader.physical a hk h
  exact (Test.bit b).both (Test.bit (Destination.read c hq t).1)

theorem checkedProgram (a : Num C k) (c : Num C q)
    (hk : ∀ x, 0 < k x) (hq : ∀ x, 0 < q x) (h : Emit C w) :
    Test C (fun x => Accept (Wire.program (k x) (q x)) (w x)) := by
  obtain ⟨b,_,n,t⟩ := Count.read h
  have l := Address.width a hk
  have z := Address.width c hq
  have d := constant C 0
  have y := Stream.total .rules t d d a n l z
  simp only [programIff]
  refine Test.both ((Test.bit b).both ?_) (Test.bit (Destination.read c hq y).1)
  apply Test.all n (f:=fun x i => Accept (rule (k x) (q x))
    (pastRules (k x) (q x) i.val (Count.rest (w x))))
  have g := constant (extend n) 0
  have u := Stream.total .rules (lift n t) g g (lift n a) (index n) (lift n l) (lift n z)
  exact checkedRule (lift n a) (lift n c) (fun u => hk u.1) (fun u => hq u.1) u

end ATL.Complexity.Implicit.Validate
