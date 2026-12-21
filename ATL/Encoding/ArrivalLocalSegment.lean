import ATL.Encoding.ArrivalGaugeHalt

/-! A first-halt certificate permits a control to be called in another
program without specifying its behavior after the return. -/
namespace ATL.Encoding.Listed.Forward.Local
variable {Q R : Type} (P : Program Q) (M : Program R)

theorem trace {α : Type} (embed : α → State R) (path : Nat → α)
    (n : Nat) (link : ∀ i, i < n → step M (embed (path i)) = embed (path (i+1))) :
    run M n (embed (path 0)) = embed (path n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [add M n,ih (fun i h => link i (by omega))]
    exact link n (by omega)

theorem segment (embed : State Q → State R)
    (link : ∀ x, P.final x.pc = false → step M (embed x) = embed (step P x))
    {x y : State Q} {n : Nat}
    (h : run P n x = y ∧ ∀ i, P.final (run P i x).pc = true ↔ n ≤ i) :
    run M n (embed x) = embed y := by
  rw [← h.1]
  apply trace M embed (fun i => run P i x)
  intro i lt
  have g : P.final (run P i x).pc = false :=
    Bool.eq_false_iff.mpr (fun e => Nat.not_le_of_lt lt ((h.2 i).mp e))
  rw [link _ g,add P i]
  rfl

end ATL.Encoding.Listed.Forward.Local
