import ATL.Complexity.ImplicitScanTest

/-! Physical guard reader. Every input receives the same length-based
sampling deadline, including truncated and reserved tokens. -/
namespace ATL.Complexity.Implicit.Reader
open Encoding Guarded ATSStack

open ATSPromise
open ATSPromise.Syntax (K Q pos link)
open ATSPrintIndex (unary)
open ATSRetained.Family
variable {X : Type} {C : Context X} {k n : X → Nat} {w : X → Word}

theorem port (j : K) (b : Num C k) (hp : ∀ x, 0 < k x)
    (h : Emit C w) (g : Num C n) :
    Emit C (fun x => (scanner.runFrom (entry (k x) (n x) 1 (w x))
      (2*(w x).length+1)).stacks j) := by
  have t := plus (product (constant C 2) (size h)) (constant C 1)
  have z := Address.width b hp
  have d := Sample.run scanner link j (h.pair (g.pair ((constant C 1).pair ((constant C 0).pair z)))) t
  have e (x : X) : scanner.enter link (Sum.elim (fun _ : Unit => w x)
      (Sum.elim (fun _ : Unit => unary (n x))
      (Sum.elim (fun _ : Unit => unary 1)
      (Sum.elim (fun _ : Unit => unary 0)
        (fun _ : Unit => unary (indexWidth (k x))))))) =
      entry (k x) (n x) 1 (w x) := by
    unfold Program.enter entry pos
    congr 1
    funext i
    cases i <;> rfl
  simpa only [e] using d

theorem physical (a : Num C k) (hp : ∀ x, 0 < k x) (h : Emit C w) :
    Bit C (fun x => ((Wire.field (k x)).run (w x)).1.isSome) ∧
    Emit C (fun x => after (k x) (w x)) := by
  refine ⟨?_,port .src a hp h (size h)⟩
  apply Test.toBit
  have n := plus (size h) (constant C 1)
  simp only [recognizes]
  apply Test.all n (f:=fun x i => observe (k x) i.val 1 (w x) (2*(w x).length+1))
  have g (j : K) := port j (lift n a) (fun u => hp u.1) (lift n h) (index n)
  exact localTest (lift n a) (fun u => hp u.1) (g .src) (g .slots)

end ATL.Complexity.Implicit.Reader
