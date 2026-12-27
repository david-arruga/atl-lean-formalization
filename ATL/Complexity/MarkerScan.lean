import ATL.Complexity.MarkerConsume

/-! Every payload is printed exactly once, with a fixed polynomial bound on all probes. -/
namespace ATL.Complexity.Marker
open HardLogic HardFragment Encoding
variable {S T : Type} {p q : Nat}

open ATSPromise ATSPromise.Syntax ATSRetained.Family
variable {k N : Nat}
variable {X : Type} {C : Context X} {d b : X → Nat} {w : X → Word}

def scan (p : Nat) (w : Word) (P : Word → Word) :=
  sweep 1 p 1 w w.length (fun _ => 2*w.length+1) P

theorem done (n : Nat) (t : Nat → Nat) (b : FlatSAT.clocked [] n t) (P : Word → Word) :
    sweep 1 p 0 [] n t P = [] := by
  have e (i : Nat) : piece 1 p i 0 [] (t i) P = [] := by
    have d : scanner.Path (entry 1 p i 0 []) 1 (pos .done [] i 0 1 (indexWidth p) 0) := by
      cases i <;> exact .step rfl
    unfold piece
    rw [scanner.stable d (b:=true) rfl (by have := b.2 i; omega)]
    rfl
  simp [sweep,e]

theorem scan_eq (f : InputFormula 1 p) (P : Word → Word) :
    scan p (putTree f []) P = (FlatSAT.windows f []).flatMap P := by
  obtain ⟨n,t,h,e⟩ := consume f [] 0 (putTree f []).length (fun _ => 2*(putTree f []).length+1)
    ⟨Nat.le_refl _,fun _ => Nat.le_refl _⟩ P
  rw [done n t h,List.append_nil] at e
  exact e

theorem emit (a : Num C d) (hp : ∀ i, 0 < d i) (g : Emit C w) {P : X → Word → Word}
    (j : Emit (extend (size g))
      (fun z => P z.1 (FlatSAT.probe 1 (d z.1) (w z.1) z.2.val))) :
    Emit C (fun i => scan (d i) (w i) (P i)) := by
  unfold scan sweep
  apply enumerate (size g)
  have n := size g
  have r := port .slots (constant _ 1) (lift n a) (fun z => hp z.1) (lift n g) (index n)
  have l := lookup r (constant _ 0) Option.isNone
  have t (w : Word) : w[0]?.isNone = w.isEmpty := by cases w <;> rfl
  simp only [t] at l
  exact branch l (fixed _ []) j

end ATL.Complexity.Marker
