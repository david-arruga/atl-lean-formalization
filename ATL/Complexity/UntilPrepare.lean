import ATL.Complexity.TargetSave

/-! Synchronize the guard with the saved target, initializing all clock
cells and installing the target as the zeroth until layer. -/
namespace ATL.Complexity.UntilPrepare
open Encoding RegionPass DecisionLink TickPath TrackProduct TransportMotion
variable (x : GameInput) (i : Nat) (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val
local notation "L" => ReportSource.start x r st
local notation "D" => List.length (RegionTape.cells (r :: st))
local notation "N" => List.length (encodeGame x)

open FrozenTrack FrozenMap
variable (t : Report x.states.val)
local notation "J" => ReportSource.start x r (t :: st)
local notation "V" => pin x i (r :: t :: st)
local notation "W" => tape empty (V)
local notation "B" => ReportSource.start x t st
local notation "M" => List.length (RegionTape.cells (r :: t :: st))

def combine (z : Symbol 21) (b : Bool) :=
  let v := z == .input true
  (freeze b v true,v)

theorem align (h : i < N) :
    Call (FrozenMap.machine combine) i
      (tape (TargetSave.aux x st t) (RegionSweep.layout x (r :: st)))
      (2*i+2*D+10) true i
      (tape (FrozenGate.store x st empty r t 0) (RegionSweep.layout x (t :: st))) := by
  apply FrozenMap.call x i r st h t empty (TargetSave.saved t) (FrozenGate.saved r t 0)
  intro j
  unfold combine TargetSave.saved FrozenGate.saved
  cases atS t j <;> simp <;> rfl

abbrev machine := DecisionSeq.follow TargetSave.machine
  (DecisionSeq.follow (lift view GuardProjection.handler) (FrozenMap.machine combine))

def time (n : Nat) := StackDisj.cost n + 2*(2*n+2*(n*(n+1))+10)

variable (c : Vector Bool x.players.val)
theorem call (h : CounterCriterion.Site x i (.until c))
    (room : (r :: t :: st).length ≤ x.formula.decode.nodeCount) :
    ∃ d ≤ time N, Call machine i (base x (r :: t :: st)) d true i
      (tape (FrozenGate.store x st empty r t 0) (RegionSweep.layout x (t :: st))) := by
  have l := (RemainingMarks.initial x).below i (List.mem_reverse.mpr h.1)
  have f := RegionTape.footprint x (r :: t :: st) room
  have a := RegionTape.footprint x (r :: st) (by simp at room ⊢; omega)
  obtain ⟨d,u,p⟩ := GuardProjection.indexed x i c r t st h room
  exact ⟨_,by unfold time; omega,DecisionSeq.pass (TargetSave.call x i r st t l)
    (DecisionSeq.pass (liftCall (TargetSave.aux x st t) p) (align x i r st t l))⟩

theorem quadratic (n : Nat) : time n ≤ 12*(n+2)^2 := by
  simp only [time,StackDisj.cost,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one]
  rw [Nat.mul_left_comm n 2 n]
  omega

end ATL.Complexity.UntilPrepare
