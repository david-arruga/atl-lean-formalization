import ATL.Complexity.ImplicitEvalPiece

/-! A common deadline for all prefix probes allows exact concatenation across nested guards. -/
namespace ATL.Complexity.Implicit.Evaluate
open Encoding Guarded ATSStack

open Reader
open ATSPromise.Syntax (K pos)
variable {k : Nat}

def block (v : Fin k → Nat) (s : Nat) (w : Word) (t i : Nat) :=
  let y := scanner.runFrom (entry k i s w) t
  if (y.stacks .slots).isEmpty then [] else piece k (assignment v) (y.stacks .src)

def trace (v : Fin k → Nat) (s : Nat) (w : Word) (t : Nat → Nat) (n : Nat) :=
  (List.range n).flatMap (fun i => block v s w (t i) i)

theorem shiftTrace {w r : Word} {d : Nat} (h : Token k w d r)
    (v : Fin k → Nat) (s n : Nat) (t : Nat → Nat) (l : ∀ i, 2*w.length+1 ≤ t i) :
    ∃ b : Nat → Nat, (∀ i, 2*r.length+1 ≤ b i) ∧ trace v (s+1) w t (n+1) =
      piece k (assignment v) w ++ trace v (s+d) r b n := by
  have l0 := l 0
  have a : scanner.Path (entry k 0 (s+1) w) 1 (pos .done w 0 (s+1) 0 (indexWidth k) 0) :=
    .step rfl
  have f : block v (s+1) w (t 0) 0 = piece k (assignment v) w := by
    unfold block
    rw [scanner.stable a (b:=true) rfl (by omega)]
    rfl
  have all (j : Nat) : ∃ b, 2*r.length+1 ≤ b ∧
      block v (s+1) w (t (j+1)) (j+1) = block v (s+d) r b j := by
    obtain ⟨c,m,p⟩ := h.step j s
    have := l (j+1)
    refine ⟨t (j+1)-c,by omega,?_⟩
    unfold block
    conv => lhs; rw [show t (j+1) = c+(t (j+1)-c) by omega,Program.runFrom_add,p]
  refine ⟨fun j => (all j).choose,fun j => (all j).choose_spec.1,?_⟩
  rw [trace,List.range_succ_eq_map,List.flatMap_cons,f,List.flatMap_map]
  congr 1
  unfold trace
  congr 1
  funext j
  exact (all j).choose_spec.2

end ATL.Complexity.Implicit.Evaluate
