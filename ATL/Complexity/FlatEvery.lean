import ATL.Complexity.FlatSweep

/-! A bounded predicate on any guard-free formula prefix, even with an
arbitrary trailing word. Universal occurrence tests require no parse tree port. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

variable {k p : Nat}
open ATSPromise.Syntax

def every (k p : Nat) (w : Word) (P : Word → Prop) :=
  sweep k p 1 w w.length (fun _ => 2*w.length+1) P

theorem every_eq (f : Tree k p) (r : Word) (P : Word → Prop) :
    every k p (putTree f r) P ↔ visit P f r := by
  obtain ⟨n,t,h,e⟩ := consume f r 0 _ _ ⟨Nat.le_refl _,fun _ => Nat.le_refl _⟩ P
  have a : sweep k p 0 r n t P := by
    intro i
    have d : scanner.Path (entry k p i.val 0 r) 1 (pos .done r i.val 0 k (indexWidth p) 0) := by
      cases i.val <;> exact .step rfl
    unfold sample
    rw [scanner.stable d (b:=true) rfl (by have := h.2 i.val; omega)]
    exact Or.inl rfl
  exact e.trans (and_iff_left a)

open ATSPromise ATSRetained.Family
variable {X : Type} {C : Context X} {d q : X → Nat} {w : X → Word}

def probe (k p : Nat) (w : Word) (i : Nat) :=
  (scanner.runFrom (entry k p i 1 w) (2*w.length+1)).stacks .src

theorem everyTest (a : Num C d) (b : Num C q) (hp : ∀ x, 0 < q x)
    (u : Emit C w) {P : X → Word → Prop}
    (h : Test (ATSRetained.Family.extend (size u))
      (fun z => P z.1 (probe (d z.1) (q z.1) (w z.1) z.2.val))) :
    Test C (fun x => every (d x) (q x) (w x) (P x)) := by
  have n := size u
  apply Test.all n (f:=fun x i => sample (d x) (q x) i.val 1 (w x) (2*(w x).length+1) (P x))
  have g := port .slots (lift n a) (lift n b) (fun z => hp z.1) (lift n u) (index n)
  have e := lookup g (constant _ 0) Option.isNone
  have t (w : Word) : w[0]?.isNone = w.isEmpty := by cases w <;> rfl
  simp only [t] at e
  exact (Test.bit e).either h

theorem probes (a : Num C d) (b : Num C q) (hp : ∀ x, 0 < q x)
    (u : Emit C w) :
    Emit (ATSRetained.Family.extend (size u))
      (fun z => probe (d z.1) (q z.1) (w z.1) z.2.val) :=
  port .src (lift (size u) a) (lift (size u) b) (fun z => hp z.1) (lift (size u) u) (index (size u))

end ATL.Complexity.FlatSAT
