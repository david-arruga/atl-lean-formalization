import ATL.Complexity.TargetFrame

/-! Copy only the target bits to their final addresses. The stack
and all index marks stay intact. -/
namespace ATL.Complexity.TargetSave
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

open TargetFrame
def saved {q : Nat} (u : Report q) (j : Fin q) : Symbol 21 := .input (atS u j)
def aux := layer st empty (saved t)
def copy (z : FrozenTrack.Cell) := pack (source z) (active z)
abbrev machine := DecisionSeq.follow (lift view BufferTrip.enter)
  (DecisionSeq.follow skip
    (DecisionSeq.follow (FrozenSweep.machine false copy) (lift view BufferTrip.home)))

theorem sweep :
    Call (FrozenSweep.machine false copy) B W (Q+1) true (B+Q)
      (tape (aux x st t) V) := by
  apply FrozenSweep.call
  · intro j l u
    let n : Fin Q := ⟨(j-B).toNat,by omega⟩
    rw [← show B+n.val = j by unfold n; simp; omega]
    have e : source (W (B+n.val)) = .input (atS t n) := by
      rw [src,TargetFrame.suffix x r st t _ (by omega),ReportSource.bit x t st n.val n.isLt]
    constructor
    · rw [e]; exact nofun
    · rw [copy,e]
      simp only [active,tape,unpack,aux,origin,atBit,saved]
  · rw [src,TargetFrame.suffix x r st t _ (by omega),ReportSource.separator]; rfl
  · intro j le
    have l : ¬ (left st ≤ j ∧ j < left st+Q) := by rw [← origin x t st]; omega
    simp only [tape,aux,layer,dif_neg l]

theorem call (h : i < N) :
    Call machine i (base x (r :: t :: st)) (2*i+2*M+10) true i
      (tape (aux x st t) (RegionSweep.layout x (r :: t :: st))) := by
  have b := ReportSource.gap x t st
  have e := offset x r st t
  have p := DecisionSeq.pass (enter x i r (t :: st) empty h)
    (DecisionSeq.pass (cross x i r st t) (DecisionSeq.pass (sweep x i r st t)
      (leave x i r (t :: st) (aux x st t) (B+Q) (by omega))))
  rw [show i+M+5+(Q+1+(Q+1+(((i : Int)-(B+Q)).toNat+1))) = 2*i+2*M+10 by
    unfold ReportSource.start RegionTape.origin at *; omega] at p
  exact p

end ATL.Complexity.TargetSave
