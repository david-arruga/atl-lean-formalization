import ATL.Complexity.CounterSolve

/-! Composition from endpoint arrays to a mark bank. Two single-access
index programs precede a bounded-block counter program. -/
namespace ATL.Complexity.WordSolve
open IndexMemory IndexBuild PendingStack WordPath CounterKernel
open Attractor Attractor.Indexed WorklistMap
variable {n : Nat} (es : Edges n) (g : Store) (o t : Fin n → Bool) (B : Nat)
local notation "G" => build es
local notation "M" => machine g o t

open EndpointBanks IndexPasses

def index (a : IndexKernel.Input) (n E : Nat) (r : Rows) :=
  (iterate (IndexKernel.machine a E).tick (ticks n E) ⟨IndexKernel.PC.reset n,r⟩).rows

def both (a : IndexKernel.Input) (n E : Nat) (s : Store) :=
  Store.mk (index a n E s.out) (index (swap a) n E s.incoming)

def run (a : IndexKernel.Input) (E : Nat) (s : Store) (w : Work) :=
  (CounterSolve.run (both a n E s) o t w (3*n+2*E+2)).w.seen

variable (a : IndexKernel.Input) (s : Store) (w : Work)

theorem layout (input : Holds a es) : Correct (both a n es.length s) es := by
  obtain ⟨z,h,p,q⟩ := complete a (n+es.length) s es input (by omega) (by omega)
  rw [both,index,index,result p,result q]
  exact h

theorem marks (input : Holds a es) (i : Fin n) :
    run o t a es.length s w i.val = 1 ↔ (solve es o t).counters.seen i = true :=
  CounterSolve.executable es _ o t (layout es a s input) w i

theorem path (input : Holds a es) (room : n+es.length ≤ B) :
    ∃ z, Correct z es ∧
      Path (IndexKernel.machine a es.length) B ⟨.reset n,s.out⟩ (ticks n es.length) ⟨.done,z.out⟩ ∧
      Path (IndexKernel.machine (swap a) es.length) B ⟨.reset n,s.incoming⟩
        (ticks n es.length) ⟨.done,z.incoming⟩ ∧
      ∃ d, 2*ticks n es.length + d ≤ 9*n+24*es.length+6 ∧ ∃ y,
        Path (machine z o t) B ⟨.init n,w⟩ d ⟨.done,y⟩ ∧
        ∀ i : Fin n, y.seen i.val = 1 ↔ (solve es o t).counters.seen i = true := by
  obtain ⟨z,h,p,q⟩ := complete a B s es input (by omega) (by omega)
  obtain ⟨d,l,y,r,f⟩ := CounterSolve.solveAll es z o t B h room w
  exact ⟨z,h,p,q,d,by unfold ticks; omega,y,r,f⟩

end ATL.Complexity.WordSolve
