import ATL.Complexity.UntilPrepare

/-! Strong until on two ordinary stack frames. The target need not
satisfy the guard. All temporary tracks are blank on return. -/
namespace ATL.Complexity.UntilMachine
open Encoding RegionPass DecisionLink TickPath TrackProduct TransportMotion
variable (x : GameInput) (i : Nat) (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val
local notation "L" => ReportSource.start x r st
local notation "D" => List.length (RegionTape.cells (r :: st))
local notation "N" => List.length (encodeGame x)


open FrozenTrack
variable (t : Report x.states.val) (c : Vector Bool x.players.val)
abbrev machine := DecisionSeq.follow UntilPrepare.machine FrozenFinish.finish

theorem call (h : CounterCriterion.Site x i (.until c))
    (room : (r :: t :: st).length ≤ x.formula.decode.nodeCount) :
    ∃ d ≤ 112*(N+2)^5, Call machine i (base x (r :: t :: st)) d true i
      (base x (reach x c r t Q :: st)) := by
  obtain ⟨d,a,p⟩ := UntilPrepare.call x i r st t c h room
  obtain ⟨k,b,q⟩ := FrozenFinish.untilCall x i st r t c (.inr (.inr h))
    (by simp at room; omega)
  have f := UntilPrepare.quadratic N
  have g := FrozenFinish.quintic N
  have l : (N+2)^2 ≤ (N+2)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  exact ⟨_,by omega,DecisionSeq.pass p q⟩

end ATL.Complexity.UntilMachine
