import ATL.Complexity.FrozenClock

/-! A bounded physical loop from an aligned seed and frozen operands.
The caller supplies the initial layer and removes the spent layer. -/
namespace ATL.Complexity.FrozenLoop
open Encoding RegionPass DecisionLink TickPath TrackProduct TransportMotion
variable (x : GameInput) (i : Nat) (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val
local notation "L" => ReportSource.start x r st
local notation "D" => List.length (RegionTape.cells (r :: st))
local notation "N" => List.length (encodeGame x)

open FrozenTrack FrozenMap
variable (a : Tape 21) (g t : Report x.states.val) (n : Nat)

open FrozenGate
variable (c : Vector Bool x.players.val)

abbrev machine := DecisionCycle.loop FrozenGate.machine FrozenClock.machine
def budget (m : Nat) := FrozenGate.time m + (2*m+2*(m*(m+1))+10) + 2

def state (k : Nat) :=
  tape (store x st a g t k) (RegionSweep.layout x (iter x r g t c k :: st))

theorem run (h : MaskBoundary.Strategic x i c)
    (cap : st.length < x.formula.decode.nodeCount)
    (k : Nat) (eq : n+(k+1) = Q) :
    ∃ d ≤ (k+1)*budget N, Call machine i (state x r st a g t c n) d true i
      (state x r st a g t c Q) := by
  have l := (RemainingMarks.initial x).below i (List.mem_reverse.mpr (MaskSite.strategic x i c h).1)
  induction k generalizing n with
  | zero =>
    obtain ⟨d,u,p⟩ := FrozenGate.call x i r st a g t n c h cap
    have q := FrozenClock.call x i (iter x r g t c (n+1)) st a g t n l (by omega)
    have f := RegionTape.footprint x (iter x r g t c (n+1) :: st) (by exact cap)
    rw [decide_eq_false (by omega : ¬ n+1 < Q)] at q
    have z := DecisionCycle.done p q
    rw [← show n+1 = Q by omega]
    refine ⟨_,?_,z⟩
    rw [Nat.one_mul]; unfold budget; omega
  | succ k ih =>
    obtain ⟨d,u,p⟩ := FrozenGate.call x i r st a g t n c h cap
    have q := FrozenClock.call x i (iter x r g t c (n+1)) st a g t n l (by omega)
    have f := RegionTape.footprint x (iter x r g t c (n+1) :: st) (by exact cap)
    rw [decide_eq_true (by omega : n+1 < Q)] at q
    obtain ⟨v,e,w⟩ := ih (n+1) (by omega)
    refine ⟨_,?_,DecisionCycle.again p q w⟩
    rw [Nat.succ_mul (k+1)]
    unfold budget at *; omega

theorem call (h : MaskBoundary.Strategic x i c)
    (cap : st.length < x.formula.decode.nodeCount) :
    ∃ d ≤ Q*budget N, Call machine i (state x r st a g t c 0) d true i
      (state x r st a g t c Q) := by
  have e := x.states.property
  have p := run x i r st a g t 0 c h cap (Q-1) (by omega)
  rwa [show Q-1+1 = Q by omega] at p

end ATL.Complexity.FrozenLoop
