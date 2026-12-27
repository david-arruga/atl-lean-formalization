import ATL.Complexity.ImplicitChallengeProgram

/-! Inspect a two-round challenge. The empty clause makes the
counterexample CNF false. An empty conjunction makes it true. -/
namespace ATL.Complexity.Implicit.Hard.Checks
open Encoding Guarded ATSClauses

def probe (v : Fin 4 → Bool) (t : Fin 3) (f : CNF.Form 4 := [[]]) :=
  (program (by decide : 2+2 ≤ 4) f 1).run (move v t)

def sample (i : Fin 4) := i.val == 0

#guard probe sample 0 = neg (0 : Fin 2)
#guard probe sample 1 = yes 2
#guard probe sample 2 = yes 2
#guard probe sample 2 [] = no 2
#guard probe (fun _ => false) 0 = no 2
#guard probe (fun i => sample i || i.val == 2) 0 = root (0 : Fin 2)
#guard probe (fun i => sample i || i.val == 3) 1 = no 2
#guard probe (fun _ => true) 1 = no 2
#guard (program (by decide : 2+2 ≤ 4) [] 0).rules.length = 7
#guard !ATSWide.marked (.atom 2 : InputFormula 5 3)

example {L : Language} (h : InDelta3P L) :
    ∃ V s k, InP V ∧ Sequential.Represents V s k L := Sequential.sequential h

example {m p l : Nat} (u : p+p ≤ l) (b : l ≤ m) (f : CNF.Form m)
    {T : Node p → Prop} {a : Fin p → Bool} {r : Fin p} (d : Agrees T a r) :
    force (Nat.le_trans u b) l f r T ↔ ask u f a r := strategic u b f d

end ATL.Complexity.Implicit.Hard.Checks
