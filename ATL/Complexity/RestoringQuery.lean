import ATL.Complexity.ReturnPins

/-! An indexed stack with one row flag. The query consumes no report
copy or other external data and restores its full input on both answers. -/
namespace ATL.Complexity.RestoringQuery
open Encoding DecisionLink TickPath TrackProduct TransportMotion RegionPass
  PinEntry QueryTransport QueryView BoundaryBoard
variable (x : GameInput) (s : Fin x.states.val) (i : Nat) (st : List (Report x.states.val))
local notation "A" => WordAddress.start x s
local notation "B" => FieldDirectory.finish (GameStream.row true x s)
local notation "H" => ReadoutPrefix.pos x
local notation "R" => ReadoutPrefix.limit x
local notation "N" => List.length (encodeGame x)
local notation "G" => WindowAddress.base x s

open ReturnPins
abbrev core := BooleanLink.machine (fun b _ => b) ReportQuery.machine WorkReset.machine
abbrev machine := DecisionSeq.follow ReturnPins.enter
  (BooleanLink.machine (fun b _ => b) (lift (plain 0 alphabet) core) ReturnPins.exit)

variable (c : Vector Bool x.players.val) (r : Report x.states.val)
local notation "J" => RowLookup.first x s
local notation "V" => ReturnPins.input x s (r :: st)
local notation "Z" => atS (RegionPass.next x c r) s

theorem call (h : MaskBoundary.Strategic x i c) (cap : st.length < x.formula.decode.nodeCount) :
    ∃ t ≤ 63*(N+2)^3, Call machine i V t Z i V := by
  have site := (MaskSite.strategic x i c h).1
  obtain ⟨_,_,a,b,d,f⟩ := BoundaryPositions.order x s i site
  have lt : J < i := by omega
  obtain ⟨t,l,p⟩ := ReportQuery.call x s i st c r h cap
  have g := BooleanLink.call (fun b _ => b) p (WorkReset.call x s i (r :: st) r site)
  have q := TrackProduct.call (plain 0 alphabet) (pair J i) g
  have u := DecisionSeq.pass (beginCall x s i (r :: st) lt)
    (BooleanLink.call (fun b _ => b) q (endCall x s i (r :: st) lt))
  have bound := (GameBounds.decoded (x := x) (w := encodeGame x) (by simp)).states
  have sq := Nat.mul_le_mul_right (N+2) (Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) 2)
  rw [← Nat.pow_succ] at sq
  change 4*(N+2) ≤ (N+2)^3 at sq
  exact ⟨_,by omega,u⟩

theorem semantic (h : MaskBoundary.Strategic x i c) (cap : st.length < x.formula.decode.nodeCount)
    {P : Fin x.states.val → Prop} (rep : Represents r P) :
    ∃ t ≤ 63*(N+2)^3, ∃ b, Call machine i V t b i V ∧
      (b = true ↔ x.game.toModel.cpre (InputFormula.members c) P s) := by
  obtain ⟨t,l,p⟩ := call x s i st c r h cap
  exact ⟨t,l,_,p,next_correct x c rep s⟩

theorem nextBit (h : CounterCriterion.Site x i (.next c))
    (cap : st.length < x.formula.decode.nodeCount) :
    ∃ t ≤ 63*(N+2)^3, Call machine i V t
      (CounterRegions.pass x (encodeGame x) c r.bits (fun _ z => z))[s.val] i V := by
  rw [CounterRegions.exactNext x (by simp) c r]
  exact call x s i st c r (.inl h) cap

end ATL.Complexity.RestoringQuery
