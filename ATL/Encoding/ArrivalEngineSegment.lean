import ATL.Encoding.ArrivalEngineCalls

/-! Join runs without duplicating an already executed width calculation. -/
namespace ATL.Encoding.Listed.Forward.Engine
theorem trace {α : Type} (embed : α → State) (path : Nat → α)
    (n : Nat) (link : ∀ i, i < n → step (embed (path i)) = embed (path (i+1))) :
    run n (embed (path 0)) = embed (path n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [add n,ih (fun i h => link i (by omega))]
    exact link n (by omega)

theorem segment {Q : Type} (P : Local.Program Q) (embed : Local.State Q → State)
    (link : ∀ x, P.final x.pc = false → step (embed x) = embed (Local.step P x))
    {x y : Local.State Q} {n : Nat}
    (h : Local.run P n x = y ∧ ∀ i, P.final (Local.run P i x).pc = true ↔ n ≤ i) :
    run n (embed x) = embed y := by
  rw [← h.1]
  apply trace embed (fun i => Local.run P i x)
  intro i lt
  have g : P.final (Local.run P i x).pc = false :=
    Bool.eq_false_iff.mpr (fun e => Nat.not_le_of_lt lt ((h.2 i).mp e))
  rw [link _ g,Local.add P i]
  rfl

def remaining (x : GameInput) :=
  (Census.time x+1 + (Gauge.widthTime (Prime.total x)+1 +
    Gauge.addressTime (Prime.total x) x.states.val)) + 1

theorem split (x : GameInput) :
    Prime.time x = Gauge.widthTime x.states.val + 1 + remaining x := by
  rw [Prime.time,remaining,Nat.add_assoc _ _ 1]

theorem resume (x : GameInput) :
    let a := Prime.count (Census.start x)
    Local.run Prime.prog (remaining x) a = Prime.ready x ∧
    ∀ n, Prime.prog.final (Local.run Prime.prog n a).pc = true ↔ remaining x ≤ n := by
  intro a
  unfold a
  rw [← Prime.readWidth,← Local.add,← split]
  refine ⟨(Prime.execution x).1,fun n => ?_⟩
  rw [← Local.add,(Prime.execution x).2,split]
  omega

end ATL.Encoding.Listed.Forward.Engine
