import ATL.Complexity.ATSCellGate

/-! Dispatch without side data. The source and state index are
recovered from the sequential packet. An unused state address
has no witness, and no indexing outside the directory is required. -/
namespace ATL.Complexity.ATSCell
open Encoding Listed ATSPromise ATSRetained.Family

def window (s : Source) (m : Nat) :=
  (putTree s.formula []).drop (size s - m)

def root (s : Source) (h : Word) :=
  bit h (slot (rad s) (size s) (width s) s.start.val) = true

/-- The suffix scheduler works with any physical local predicate.
The predicate and its implementation are fixed before the input. -/
structure Rule where
  run : (s : Source) → Word → Word → Word → Fin s.states.val → Nat → Prop
  physical : ∀ {X : Type} {C : Context X} {s : X → Source} {w h z : X → Word}
    {j : X → Nat} {i : (x : X) → Fin (s x).states.val},
    View C s → Num C (fun x => rad (s x)) → Emit C h → Emit C w → Emit C z →
    Num C (fun x => (i x).val) → Num C j →
    Test C (fun x => run (s x) (h x) (w x) (z x) (i x) (j x))

def standard : Rule := ⟨gateAt, @gateTest⟩

namespace Rule
variable (R : Rule)

def dispatch (s : Source) (h z : Word) (r : Nat) :=
  ∃ i : Fin s.states.val, state (rad s) r = i.val ∧
    R.run s h (window s (remaining (rad s) r)) z i (iteration (rad s) r)

def body (s : Source) (h z : Word) (r : Nat) :=
  (r = span (wire s)-1 ∧ root s h) ∨ (¬r = span (wire s)-1 ∧ dispatch R s h z r)

variable {X : Type} {C : Context X} {s : X → Source} {h z : X → Word} {r : X → Nat}

theorem dispatchTest (v : View C s) (b : Num C (fun x => rad (s x)))
    (d : Emit C h) (a : Emit C z) (n : Num C r) :
    Test C (fun x => dispatch R (s x) (h x) (z x) (r x)) := by
  have pos (x : X) : 0 < rad (s x) := by unfold rad base; omega
  have y := sub n (constant C 1)
  have f := quotient y b pos
  have t := quotient f b pos
  have j := remainder f b pos
  have i := remainder y b pos
  have w := cut (sub (ATSRetained.Family.size v.formula) t) v.formula
  have q := v.states
  apply Test.someIndex q (f:=fun x u => state (rad (s x)) (r x) = u.val ∧
    R.run (s x) (h x) (window (s x) (remaining (rad (s x)) (r x))) (z x) u
      (iteration (rad (s x)) (r x)))
  apply Test.both
  · exact (Test.bit (equal (lift q i) (index q))).iff (by intro u; exact beq_iff_eq)
  · exact R.physical (X:=Item (fun x => (s x).states.val)) (s:=fun u => s u.1)
      (i:=fun u => u.2) (v.up q) (lift q b) (lift q d) (lift q w) (lift q a) (index q) (lift q j)

theorem bodyTest (v : View C s) (u : Emit C (fun x => wire (s x)))
    (d : Emit C h) (a : Emit C z) (n : Num C r) :
    Test C (fun x => body R (s x) (h x) (z x) (r x)) := by
  have b := radix (s:=s) u
  have g : Test C (fun x => r x = span (wire (s x))-1) :=
    (Test.bit (equal n (sub (power b 4) (constant C 1)))).iff (by intro x; exact beq_iff_eq)
  have t := Test.bit (bitRead d (code b (ATSRetained.Family.size v.formula) v.states v.start))
  exact (g.both t).either (g.neg.both (dispatchTest R v b d a n))

end Rule

variable {X : Type} {C : Context X} {s : X → Source} {h z : X → Word} {r : X → Nat}

def dispatch := Rule.dispatch standard

def body := Rule.body standard

theorem dispatchTest (v : View C s) (b : Num C (fun x => rad (s x)))
    (d : Emit C h) (a : Emit C z) (n : Num C r) :
    Test C (fun x => dispatch (s x) (h x) (z x) (r x)) :=
  Rule.dispatchTest standard v b d a n

theorem bodyTest (v : View C s) (u : Emit C (fun x => wire (s x)))
    (d : Emit C h) (a : Emit C z) (n : Num C r) :
    Test C (fun x => body (s x) (h x) (z x) (r x)) :=
  Rule.bodyTest standard v u d a n

end ATL.Complexity.ATSCell
