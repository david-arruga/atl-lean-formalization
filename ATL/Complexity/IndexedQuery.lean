import ATL.Complexity.PinEntry

/-! Enter on an actual strategic instruction. The input still requires
the separate game and report layer and row/header markers. All indexed
stack cells are preserved and the exit head is the table start. -/
namespace ATL.Complexity.IndexedQuery
open Encoding DecisionLink TickPath MaskBoundary TrackProduct QueryTransport
  PinEntry RegionPass

abbrev machine := DecisionSeq.follow PinEntry.machine
  (lift (plain 45 total) InstructionQuery.machine)

variable (x : GameInput) (s : Fin x.states.val) (i : Nat)
  (c : Vector Bool x.players.val) (r : Report x.states.val)
  (st : List (Report x.states.val))
local notation "A" => (WordAddress.start x s : Int)
local notation "N" => List.length (encodeGame x)
local notation "K" => x.players.val
local notation "B" => atS (RegionPass.next x c r) s
local notation "H" => (ReadoutPrefix.limit x : Int)
local notation "Z" => IndexedAtom.layoutAt x st

def layer := tape (DistanceStream.input x s r) (QueryCleanup.emptyMarks x s)
def input := board Z (layer x s r) blank
def output := tape Z (InstructionQuery.output x s r)

theorem load (h : Strategic x i c) :
    ∃ t ≤ 2*N+1, Call PinEntry.machine i (input x s r st) t true H
      (tape Z (InstructionQuery.input x s i r)) := by
  have b := MaskSite.bounds x s i c (MaskSite.strategic x i c h)
  have a := DistanceStream.room x s
  have g := gap x i c h
  have miss : ∀ j : Int, (i : Int)+3 ≤ j → j < (i : Int)+3+K → edge (Z j) = false := by
    intro j l u
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
    apply Bool.eq_false_iff.mpr
    intro p
    rcases (detected x st n).mp p with m | m
    · have := g.1 n m (by omega); omega
    · omega
  have hit : edge (Z ((i : Int)+3+K)) = true := by
    rw [show (i : Int)+3+K = ((i+3+K : Nat) : Int) by omega,detected]
    exact g.2.imp_right (fun e => Nat.le_of_eq e.symm)
  have p := enter Z (layer x s r) i
  have q := scan Z (layer x s r) i K miss hit
  have z := rewind Z (layer x s r) i K H (by omega) (by
    intro j
    simp only [header,both,board,layer,tape,unpack,DistanceStream.input,DistanceTape.view,
      FieldCell.tape,FieldCell.unpack,DistanceTape.pair,DistanceTape.fixed]
    split <;> (try split) <;> simp_all only [beq_self_eq_true] <;> grind)
  exact ⟨_,by omega,5,join (join p q) z,rfl⟩

theorem call (h : Strategic x i c) :
    ∃ t ≤ 48*(N+2)^3, Call machine i (input x s r st) t B A (output x s r st) := by
  obtain ⟨t,l,p⟩ := load x s i c r st h
  obtain ⟨u,m,q⟩ := InstructionQuery.call x s i c r (MaskSite.strategic x i c h)
  have sq := Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) 2
  have f := Nat.mul_le_mul_right (N+2) sq
  rw [← Nat.pow_succ] at f
  change 4*(N+2) ≤ (N+2)^3 at f
  exact ⟨_,by omega,DecisionSeq.pass p (TrackProduct.call (plain 45 total) Z q)⟩

theorem semantic (h : Strategic x i c) {P : Fin x.states.val → Prop} (rep : Represents r P) :
    ∃ t ≤ 48*(N+2)^3, ∃ b,
      Call machine i (input x s r st) t b A (output x s r st) ∧
      (b = true ↔ x.game.toModel.cpre (InputFormula.members c) P s) := by
  obtain ⟨t,hp,p⟩ := call x s i c r st h
  exact ⟨t,hp,_,p,next_correct x c rep s⟩

theorem stack (j : Int) :
    (read 45 total (output x s r st j)).1 = Z j := by
  rw [output,tape,unpack]

end ATL.Complexity.IndexedQuery
