import ATL.Complexity.ReportLoop

/-! No caller-supplied report on the work layer. The only active
information required at entry consists of the row and header markers. -/
namespace ATL.Complexity.StackReport
open Encoding DecisionLink TickPath TrackProduct TransportMotion RegionPass
  ReportSource ReportShuttle
variable (x : GameInput) (s : Fin x.states.val) (i : Nat)
  (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val
local notation "L" => ReportSource.start x r st
local notation "T" => ReportShuttle.state x s r st
local notation "P" => marks i none
local notation "N" => List.length (encodeGame x)

local notation "Len" => List.length (RegionTape.cells (r :: st))

def input := T Q QueryTransport.blank
abbrev machine := DecisionSeq.follow ReportShuttle.machine StagedPredecessor.machine

theorem empty (j : Int) : WordStage.seen (input x s r st j) = .blank := by
  rw [input,value,payload,if_neg (by unfold dst; omega)]

theorem exactTime :
    ReportLoop.cost i Len Q + Q*Q = 2*i+2*Len+Q+11+2*(Len+3)*Q := by
  have e := ReportLoop.sum Len Q (by rw [ReportSource.size]; omega)
  unfold ReportLoop.cost
  omega

theorem bound (h : i < N) (cap : st.length < x.formula.decode.nodeCount) :
    ReportLoop.cost i Len Q ≤ 5*(N+2)^3 := by
  have l := RegionTape.footprint x (r :: st) (by exact cap)
  have q := (GameBounds.decoded (x := x) (w := encodeGame x) (by simp)).states
  have g := exactTime x i r st
  have sq : Len+3 ≤ (N+2)^2 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one] at l ⊢
    omega
  have a := Nat.mul_le_mul (Nat.mul_le_mul_left 2 sq) (show Q ≤ N+2 by omega)
  rw [Nat.mul_assoc 2 ((N+2)^2),← Nat.pow_succ] at a
  change 2*(Len+3)*Q ≤ 2*(N+2)^3 at a
  have b := Nat.mul_le_mul_right (N+2) (Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) 2)
  rw [← Nat.pow_succ] at b
  change 4*(N+2) ≤ (N+2)^3 at b
  have d : 2*(N+2)^2 ≤ (N+2)^3 := by
    rw [Nat.pow_succ,Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
  omega

theorem call (h : MaskBoundary.Strategic x i c)
    (cap : st.length < x.formula.decode.nodeCount) :
    ∃ t ≤ 54*(N+2)^3, Call machine i (input x s r st) t (atS (RegionPass.next x c r) s)
      (WordAddress.start x s) (IndexedQuery.output x s r (r :: st)) := by
  have b := MaskSite.bounds x s i c (MaskSite.strategic x i c h)
  have l := bound x i r st (by omega) cap
  obtain ⟨t,g,p⟩ := StagedPredecessor.call x s i c r (r :: st) h
  exact ⟨_,by omega,DecisionSeq.pass (ReportLoop.call x s i r st (by omega)) p⟩

end ATL.Complexity.StackReport
