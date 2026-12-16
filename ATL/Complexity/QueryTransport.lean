import ATL.Complexity.QueryView

/-! Running FrameQuery on an overlay consumes exactly its original ticks.
The background and all temporary symbols are restored on either answer. -/
namespace ATL.Complexity.QueryTransport
open Encoding DecisionLink TickPath TrackProduct QueryView RegionPass WindowAddress

abbrev total := size QueryView.width 72

def passive : View 72 QueryView.width where
  put y x := @pack QueryView.width 72 x y
  get z := (read QueryView.width 72 z).swap
  law x y := by simp [unpack]

def source : View 3 864 where
  put y x := @pack 864 3 x y
  get z := (read 864 3 z).swap
  law x y := by simp [unpack]

def blank : Tape 72 := fun _ => .blank
def store (s : Tape QueryView.width) : Tape total := tape s blank

abbrev search := lift (overlay project) FrameQuery.machine
abbrev sweep (erase : Bool) := lift passive (lift (plain 864 3) (MenuWindow.machine erase))
abbrev prepare := lift passive (@lift 3 864 _ source (ResponseShift.preparedMachine true))

variable (x : GameInput) (s : Fin x.states.val) (c : Vector Bool x.players.val)
  (r : Report x.states.val)
local notation "A" => (WordAddress.start x s : Int)
local notation "L" => WindowAddress.base x s
local notation "D" => List.length (menu x s)
local notation "N" => List.length (encodeGame x)
local notation "B" => atS (RegionPass.next x c r) s

theorem query :
    let v := store (joined x s c r true)
    ∃ t ≤ 21*(N+2)^3, Call search (A-1) v t B (A-1) v := by
  obtain ⟨t,h,q,p,e⟩ := GameQuery.call x s c r [] [] []
  have u := TapeShift.translate (-L) p
  have pos : GameQuery.position x s [] - -L = A-1 := by
    simp only [GameQuery.position,List.length_nil,WindowAddress.base,menu]
    omega
  simp only [TapeShift.shift,pos,← Int.sub_eq_add_neg,← QueryView.frame] at u
  have z := TrackProduct.call (overlay project) (joined x s c r true)
    (M := FrameQuery.machine) (ans := B) (t := t) (i := A-1) (j := A-1) (u := fun j => project (joined x s c r true j)) (w := fun j => project (joined x s c r true j)) ⟨q,u,e⟩
  rw [clean] at z
  exact ⟨t,h,z⟩

theorem window (erase : Bool) :
    Call (sweep erase) (if erase then A-1 else A) (store (joined x s c r erase))
      (2*D + if erase then 2 else 3) true (if erase then A else A-1)
      (store (joined x s c r (!erase))) := by
  have p := MenuWindow.call L A c.toList.reverse erase (by unfold WindowAddress.base; omega)
  dsimp only at p
  rw [show (A-L-1).toNat = D by unfold WindowAddress.base; omega] at p
  exact TrackProduct.call passive blank
    (TrackProduct.call (plain 864 3) (ResponseShift.streamOutput x s r) p)

def input := store (tape (DistanceStream.input x s r) (marks x s c false))

theorem start :
    ∃ t ≤ 22*(N+2)^3, Call prepare (ReadoutPrefix.limit x) (input x s c r) t true A
      (store (joined x s c r false)) := by
  obtain ⟨t,h,p⟩ := ResponseShift.prepared x s r true
  exact ⟨t,h,TrackProduct.call passive blank (TrackProduct.call source (marks x s c false) p)⟩

abbrev localQuery := DecisionSeq.follow (sweep false)
  (BooleanLink.machine (fun b _ => b) search (sweep true))

theorem local_call :
    let v := store (joined x s c r false)
    ∃ t ≤ 21*(N+2)^3 + 4*D+5, Call localQuery A v t B A v := by
  obtain ⟨t,h,p⟩ := query x s c r
  have q := DecisionSeq.pass (window x s c r false)
    (BooleanLink.call (fun b _ => b) p (window x s c r true))
  refine ⟨_,?_,q⟩
  simp only [Bool.false_eq_true,if_false,if_true]
  omega

abbrev machine := DecisionSeq.follow prepare localQuery

theorem call :
    ∃ t ≤ 44*(N+2)^3, Call machine (ReadoutPrefix.limit x) (input x s c r) t B A
      (store (joined x s c r false)) := by
  obtain ⟨t,h,p⟩ := start x s c r
  obtain ⟨u,l,g⟩ := local_call x s c r
  have d : D ≤ N := (SearchBounds.fits x s (w := encodeGame x) (by simp)).1
  have sm : 4*D+5 ≤ (N+2)^3 := by
    have q := Nat.mul_le_mul_right (N+2)
      (Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) 2)
    rw [← Nat.pow_succ] at q
    change 4*(N+2) ≤ (N+2)^3 at q
    omega
  exact ⟨_,by omega,DecisionSeq.pass p g⟩

theorem semantic {P : Fin x.states.val → Prop} (rep : Represents r P) :
    ∃ t ≤ 44*(N+2)^3, ∃ b,
      Call machine (ReadoutPrefix.limit x) (input x s c r) t b A
        (store (joined x s c r false)) ∧
      (b = true ↔ x.game.toModel.cpre (InputFormula.members c) P s) := by
  obtain ⟨t,h,p⟩ := call x s c r
  exact ⟨t,h,_,p,next_correct x c rep s⟩

end ATL.Complexity.QueryTransport
