import ATL.Complexity.ATSCheckedTokenTest

/-! A polynomial physical test on arbitrary formula words.
Each rescan uses at most twice the word length plus one body ticks. -/
namespace ATL.Complexity.ATSPromise.Syntax
open Encoding ATSStack ATSRetained.Family
open ATSPrintIndex (unary)
variable {X : Type} {C : Context X} {k p n : X → Nat} {w : X → Word}

def link : K → Option (Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit)
  | .src => some (.inl ())
  | .count => some (.inr (.inl ()))
  | .slots => some (.inr (.inr (.inl ())))
  | .mask => some (.inr (.inr (.inr (.inl ()))))
  | .width => some (.inr (.inr (.inr (.inr ()))))
  | .tmp => none

theorem port (j : K) (a : Num C k) (b : Num C p) (hp : ∀ x, 0 < p x)
    (h : Emit C w) (g : Num C n) :
    Emit C (fun x => (scanner.runFrom (entry (k x) (p x) (n x) 1 (w x))
      (2*(w x).length+1)).stacks j) := by
  have t := plus (product (constant C 2) (size h)) (constant C 1)
  have z := Address.width b hp
  have d := Sample.run scanner link j (h.pair (g.pair ((constant C 1).pair (a.pair z)))) t
  have e (x : X) : scanner.enter link (Sum.elim (fun _ : Unit => w x)
      (Sum.elim (fun _ : Unit => unary (n x))
      (Sum.elim (fun _ : Unit => unary 1)
      (Sum.elim (fun _ : Unit => unary (k x))
        (fun _ : Unit => unary (indexWidth (p x))))))) =
      entry (k x) (p x) (n x) 1 (w x) := by
    unfold Program.enter entry pos
    congr 1
    funext i
    cases i <;> rfl
  simpa only [e] using d

theorem tree (a : Num C k) (b : Num C p) (hp : ∀ x, 0 < p x) (h : Emit C w) :
    Test C (fun x => ∃ f : InputFormula (k x) (p x), w x = putTree f []) := by
  have n := plus (size h) (constant C 1)
  simp only [iff_tree]
  apply Test.all n (f:=fun x i => observe (k x) (p x) i.val 1 (w x) (2*(w x).length+1))
  have g (j : K) := port j (lift n a) (lift n b) (fun u => hp u.1) (lift n h) (index n)
  exact localTest (lift n a) (lift n b) (fun u => hp u.1) (g .src) (g .slots)

end ATL.Complexity.ATSPromise.Syntax
