import ATL.Complexity.ImplicitExecute
import ATL.Complexity.ImplicitTwoStates

/-! Quantifier order, materialized program length and actual stack
execution for the current row. The controller must still generate
this program and its data when the input is a raw binary word. -/
namespace ATL.Complexity.Implicit.Bank
open Encoding Guarded Boolean Listed.Relation.VM
variable {k p q : Nat} (r : Guarded.Row k p q) (c : Assignment k) (u : Fin q → Bool)

def mix (x y : Assignment (count r.menus)) : Assignment (count r.menus) :=
  fun i => if mask r.menus c i then x i else y i

theorem run_pair (x y : Assignment (count r.menus)) (w o a : Word) :
    let f := formula u r
    let d := data (mix r c x y)
    run (f.time address) (ready (f.bits address ++ w) d o a) =
      ready w d o (u (r.program.run (merge c (joint r.menus x) (joint r.menus y)))::a) := by
  dsimp only
  unfold mix
  rw [execute,matrix]

theorem local_clock {n : Nat} (h : ToExplicit.mass r ≤ n) :
    let f := formula u r
    (f.bits address).length ≤ f.time address ∧
    f.time address ≤ (4*(n+1)^2+6)*(2*(n+1)^2) := by
  obtain ⟨b,e⟩ := square u r h
  obtain ⟨l,t⟩ := cost (formula u r)
  exact ⟨l,Nat.le_trans t (Nat.mul_le_mul (by omega) e)⟩

theorem compare (s : Guarded.Input) (t : Fin s.states.val)
    (coalition : Assignment s.players.val) (goal : Fin s.states.val → Bool) :
    s.model.cpre (fun a => coalition a = true) (fun i => goal i = true) t ↔
      truth (mask (s.rows t).menus coalition) (formula goal (s.rows t)) :=
  (predecessor s t coalition goal).symm.trans (transfer goal _ coalition).symm

end ATL.Complexity.Implicit.Bank
