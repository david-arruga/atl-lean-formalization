import ATL.Complexity.ImplicitPorts

/-! First-match resolution on every rule list. Generate one bit
for each successful test and append a compulsory fallback. This
also prices all tests after an early success. -/
namespace ATL.Complexity.Implicit.Upper
open Encoding Guarded ATSRetained.Family

def hit {k q : Nat} (v : Fin k → Nat) (u : Fin q → Bool) (x : Guard k × Fin q) : Word :=
  if x.1.eval v then [u x.2] else []

theorem first {k q : Nat} (v : Fin k → Nat) (u : Fin q → Bool) (t : Fin q)
    (rs : Rules k q) :
    ((rs.flatMap (hit v u) ++ [u t]).head?).getD false = u (choose v t rs) := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    obtain ⟨g,i⟩ := a
    cases e : g.eval v <;> simp [hit,choose,e] at * <;> exact ih

variable {X : Type} {C : Context X} {k q : X → Nat}
  {v : (x : X) → Fin (k x) → Nat} {u : (x : X) → Fin (q x) → Bool}
  {r : (x : X) → Guarded.Program (k x) (q x)}

theorem resolve
    (n : Num C (fun x => (r x).rules.length))
    (b : Bit C (fun x => u x (r x).fallback))
    (g : Bit (extend n) (fun x => ((r x.1).rules.get x.2).1.eval (v x.1)))
    (d : Bit (extend n) (fun x => u x.1 ((r x.1).rules.get x.2).2)) :
    Bit C (fun x => u x (choose (v x) (r x).fallback (r x).rules)) := by
  have t := enumerate n (f:=fun x i => hit (v x) (u x) ((r x).rules.get i))
    (branch g d (fixed _ []))
  have a : Emit C (fun x => (r x).rules.flatMap (hit (v x) (u x))) := by
    simp only [list_eq (r _).rules (hit _ _)]
    exact t
  have l := ATSRetained.Family.lookup (append a b) (constant C 0) (fun i => i.getD false)
  simpa only [← List.head?_eq_getElem?,first] using l

end ATL.Complexity.Implicit.Upper
