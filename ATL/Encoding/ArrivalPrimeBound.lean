import ATL.Encoding.ArrivalPrimePrepare

/-! A single budget for initialization and the complete restoring
pass. Both the original and expanded domains fit the input length. -/
namespace ATL.Encoding.Listed.Forward.Prime
open Wire.Pull.Header Slices

def time (x : GameInput) :=
  (Gauge.widthTime x.states.val+1 + (Census.time x+1 +
    (Gauge.widthTime (total x)+1 + Gauge.addressTime (total x) x.states.val))) + 1

theorem execution (x : GameInput) :
    Local.run prog (time x) (start x) = ready x ∧
    ∀ n, prog.final (Local.run prog n (start x)).pc = true ↔ time x ≤ n := by
  have g : Local.run prog (time x - 1) (start x) = before x := by
    rw [time,Nat.add_sub_cancel,Local.add,readWidth,Local.add,measure,Local.add,targetWidth,seed]
  exact Local.halt _ g rfl (release x) rfl

theorem physical (x : GameInput) :
    Local.after prog (2*time x) (Local.install (start x)) = Local.install (ready x) ∧
    ∀ n, Local.stopped prog (Local.after prog n (Local.install (start x))).phase = true ↔
      2*time x ≤ n := Local.physical prog (execution x)

theorem width_le (n N : Nat) (h : n ≤ N) : Gauge.widthTime n ≤ 2*N^2+5*N+5 := by
  have g := Nat.le_trans (Gauge.cost_le (n-1) [])
    (Nat.mul_le_mul (show n-1 ≤ N by omega) (show 2*(([] : Word).length+(n-1))+3 ≤ 2*N+3 by
      simp only [List.length_nil]; omega))
  rw [Nat.mul_add N,Nat.mul_left_comm N 2,← Nat.pow_two,Nat.mul_comm N 3] at g
  have a := size_build (n-1)
  unfold Gauge.widthTime
  omega

theorem address_le (u q N : Nat) (h : q < u) (f : u ≤ N) :
    Gauge.addressTime u q ≤ 4*N^2+4*N+2 := by
  have w : indexWidth u ≤ N := by
    unfold indexWidth
    have := Nat.log2_le_self (u-1)
    omega
  have g := Nat.le_trans (Gauge.cost_le q (List.replicate (indexWidth u) false))
    (Nat.mul_le_mul (show q ≤ N by omega)
      (show 2*((List.replicate (indexWidth u) false).length+q)+3 ≤ 4*N+3 by
        rw [List.length_replicate]; omega))
  rw [Nat.mul_add N,Nat.mul_left_comm N 4,← Nat.pow_two,Nat.mul_comm N 3] at g
  unfold Gauge.addressTime
  omega

def budget (N : Nat) := 19*N^2 + 31*N + 19

theorem aggregate (x : GameInput) : time x ≤ budget (encodeGame x).length := by
  have a : total x ≤ (encodeGame x).length := by
    rw [total,capacity_eq,states]
    have := GameBounds.joint x
    omega
  have h : x.states.val < total x := Ticket.start x
  have f := width_le _ _ a
  have g := width_le x.states.val (encodeGame x).length (by omega)
  have z := address_le _ _ _ h a
  have q := Census.aggregate x
  unfold Census.budget at q
  unfold time budget
  omega

end ATL.Encoding.Listed.Forward.Prime
