import ATL.Complexity.WordStage

/-! A physical predecessor query from an indexed instruction, a staged
report and boundary markers. The indexed tape, including the stack, is
preserved. The workspace retains the copied word on return. -/
namespace ATL.Complexity.StagedPredecessor
open Encoding DecisionLink TickPath MaskBoundary TrackProduct QueryTransport
  PinEntry RegionPass

abbrev machine := DecisionSeq.follow WordStage.machine IndexedQuery.machine

variable (x : GameInput) (s : Fin x.states.val) (i : Nat)
  (c : Vector Bool x.players.val) (r : Report x.states.val)
  (st : List (Report x.states.val))
local notation "A" => (WordAddress.start x s : Int)
local notation "N" => List.length (encodeGame x)
local notation "B" => atS (RegionPass.next x c r) s

def input := WordStage.stage x s r st 0 none

theorem vacant (j : Int) (l : 0 ≤ j) :
    WordStage.seen (input x s r st j) = .blank := by
  simp [input,WordStage.seen,WordStage.inner,WordStage.stage,board,tape,unpack,
    WordStage.layer,FieldCell.unpack,Int.not_lt.mpr l]

theorem call (h : Strategic x i c) :
    ∃ t ≤ 49*(N+2)^3, Call machine i (input x s r st) t B A (IndexedQuery.output x s r st) := by
  have b := MaskSite.bounds x s i c (MaskSite.strategic x i c h)
  have p := WordStage.call x s i r st (by omega)
  obtain ⟨t,l,g⟩ := IndexedQuery.call x s i c r st h
  have a := Nat.mul_le_mul_right (N+2) (Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) 2)
  rw [← Nat.pow_succ] at a
  change 4*(N+2) ≤ (N+2)^3 at a
  exact ⟨_,by omega,DecisionSeq.pass p g⟩

theorem semantic (h : Strategic x i c) {P : Fin x.states.val → Prop} (rep : Represents r P) :
    ∃ t ≤ 49*(N+2)^3, ∃ b,
      Call machine i (input x s r st) t b A (IndexedQuery.output x s r st) ∧
      (b = true ↔ x.game.toModel.cpre (InputFormula.members c) P s) ∧
      ∀ j, (read 45 total (IndexedQuery.output x s r st j)).1 = IndexedAtom.layoutAt x st j := by
  obtain ⟨t,hp,p⟩ := call x s i c r st h
  exact ⟨t,hp,_,p,next_correct x c rep s,IndexedQuery.stack x s r st⟩

theorem nextBit (h : CounterCriterion.Site x i (.next c)) :
    ∃ t ≤ 49*(N+2)^3,
      Call machine i (input x s r (r :: st)) t
        (CounterRegions.pass x (encodeGame x) c r.bits (fun _ z => z))[s.val]
        A (IndexedQuery.output x s r (r :: st)) := by
  rw [CounterRegions.exactNext x (by simp) c r]
  exact call x s i c r (r :: st) (.inl h)

end ATL.Complexity.StagedPredecessor
