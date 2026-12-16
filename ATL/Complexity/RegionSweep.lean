import ATL.Complexity.RegionRound

/-! A complete descending traversal on one tape. The source frame and
stack tail survive and the full output is aligned with the top frame. -/
namespace ATL.Complexity.RegionSweep
open Encoding RegionPass DecisionLink TickPath TrackProduct TransportMotion RegionBuffer
variable (x : GameInput) (i : Nat) (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val
local notation "L" => ReportSource.start x r st
local notation "D" => List.length (RegionTape.cells (r :: st))
local notation "N" => List.length (encodeGame x)

variable (c : Vector Bool x.players.val)
local notation "U" => Report.bits (RegionPass.next x c r)
local notation "S" => suffix x r st (U)
local notation "W" => RowSelect.clean x (r :: st)

open RegionRound

def layout := tape blank (RowSelect.clean x st)

theorem call (h : MaskBoundary.Strategic x i c)
    (cap : st.length < x.formula.decode.nodeCount) :
    ∃ t ≤ 2*N+1+Q*budget N,
      Call machine i (layout x (r :: st)) t true i (tape (S 0) (W)) := by
  let s : Fin Q := ⟨Q-1,by have := x.states.property; omega⟩
  have e : s.val+1 = Q := by have := x.states.property; unfold s; simp; omega
  have site := (MaskSite.strategic x i c h).1
  have l := (RemainingMarks.initial x).below i (List.mem_reverse.mpr site)
  have p := retain blank (RowTraversal.last x s i (r :: st) site e)
  obtain ⟨t,a,g⟩ := run x i r st c s h cap
  rw [e,empty] at g
  rw [e] at a
  exact ⟨_,by omega,DecisionSeq.pass p g⟩

theorem next (h : CounterCriterion.Site x i (.next c))
    (cap : st.length < x.formula.decode.nodeCount) :
    ∃ t ≤ 2*N+1+Q*budget N,
      Call machine i (layout x (r :: st)) t true i
        (tape (suffix x r st (CounterRegions.pass x (encodeGame x) c r.bits (fun _ z => z)) 0) (W)) := by
  rw [CounterRegions.exactNext x (by simp) c r]
  exact call x i r st c (.inl h) cap

end ATL.Complexity.RegionSweep
