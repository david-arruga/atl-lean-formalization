import ATL.Encoding.ArrivalPreambleHalt

/-! Specialization to the validated source game, with a bound that
includes all writes and scratch transfers for the prefix. -/
namespace ATL.Encoding.Listed.Forward.Preamble
open Slices MenuControl

def time (x : GameInput) := price x.states.val (Prime.total x)

def start (x : GameInput) :=
  boot (push (putIndex x.start []) []) (push (Pilot.pair x.players.val x.atoms.val) [])
    (Prime.total x) x.states.val (indexWidth x.states.val) (indexWidth (Prime.total x))

def pointId (x : GameInput) : Fin (Prime.total x) :=
  ⟨x.start.val,Nat.lt_trans x.start.isLt (Ticket.start x)⟩

def output (x : GameInput) :=
  bits (Pilot.pair x.players.val x.atoms.val) x.states.val (pointId x)

def ready (x : GameInput) :=
  reg .done 0 (indexWidth (Prime.total x)) (push (output x) []) [] []

theorem execution (x : GameInput) :
    Local.run prog (time x) (start x) = ready x ∧
    ∀ n, prog.final (Local.run prog n (start x)).pc = true ↔ time x ≤ n :=
  complete x.start (pointId x) _ (Nat.le_of_lt (Ticket.start x)) rfl

theorem limits (x : GameInput) :
    let N := (encodeGame x).length
    Prime.total x ≤ N ∧ x.states.val ≤ N ∧ indexWidth x.states.val ≤ N ∧
    indexWidth (Prime.total x) ≤ N := by
  have a : Prime.total x ≤ (encodeGame x).length := by
    rw [Prime.total,capacity_eq,states]
    have := GameBounds.joint x
    omega
  have h : x.states.val < Prime.total x := Ticket.start x
  have := Nat.log2_le_self (Prime.total x-1)
  have := Nat.log2_le_self (x.states.val-1)
  have := x.states.property
  unfold indexWidth
  dsimp only
  omega

theorem bound (x : GameInput) :
    let N := (encodeGame x).length
    time x ≤ 2*N^2+10*N+10 := by
  intro N
  obtain ⟨a,b,c,d⟩ := limits x
  have g := Nat.mul_le_mul b (show 2*indexWidth x.states.val+3 ≤ 2*N+3 by unfold N; omega)
  change _ ≤ N*(2*N+3) at g
  rw [Nat.mul_add N,Nat.mul_left_comm N 2,← Nat.pow_two,Nat.mul_comm N 3] at g
  have f := final_le _ x.states.property
  have h := mono _ _ (Nat.le_of_lt (Ticket.start x))
  unfold time price sendTime
  dsimp only
  unfold N Prime.total at *
  omega

end ATL.Encoding.Listed.Forward.Preamble
