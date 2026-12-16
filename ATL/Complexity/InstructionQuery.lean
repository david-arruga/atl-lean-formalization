import ATL.Complexity.MaskSite

/-! One physical predecessor bit, including instruction mask transfer,
the query itself and erasure of both streams. The two mask pins and
header pins are consumed. Table and menu boundaries are retained. -/
namespace ATL.Complexity.InstructionQuery
open Encoding RegionPass DecisionLink DecisionSeq QueryTransport MaskSite QueryCleanup
  TrackProduct

abbrev clean := lift passive (StripErase.machine rule)

variable (x : GameInput) (s : Fin x.states.val) (i : Nat)
  (c : Vector Bool x.players.val) (r : Report x.states.val)
local notation "A" => (WordAddress.start x s : Int)
local notation "N" => List.length (encodeGame x)
local notation "K" => x.players.val
local notation "B" => atS (RegionPass.next x c r) s

def input := tape (tape (DistanceStream.input x s r) (emptyMarks x s))
  (MaskShuttle.pins ((i : Int)+2) (some ((i : Int)+2+K+1)))

def output := store (result x s r)

theorem load (h : Here x i c) :
    ∃ t ≤ 22*(N+2)^3+5*(N+2)^2,
      Call (follow prepare MaskShuttle.machine) (ReadoutPrefix.limit x) (input x s i r)
        t true A (store (QueryView.joined x s c r false)) := by
  obtain ⟨t,l,p⟩ := ResponseShift.prepared x s r true
  let d := setup x s i c r h
  have g := MaskCopy.call d c.toList (bits x s i c r h)
  have a := TrackProduct.call passive
    (MaskShuttle.pins ((i : Int)+2) (some ((i : Int)+2+K+1)))
    (TrackProduct.call source (emptyMarks x s) p)
  have eq : MaskCopy.initial d c.toList.length =
      tape (tape (ResponseShift.streamOutput x s r) (emptyMarks x s))
        (MaskShuttle.pins ((i : Int)+2) (some ((i : Int)+2+K+1))) := by
    rw [Vector.length_toList]; rfl
  rw [eq] at g
  exact ⟨_,Nat.add_le_add l (budget x s i c r h),pass a g⟩

abbrev finish := BooleanLink.machine (fun b _ => b) localQuery clean
abbrev machine := follow (follow prepare MaskShuttle.machine) finish

theorem call (h : Here x i c) :
    ∃ t ≤ 47*(N+2)^3, Call machine (ReadoutPrefix.limit x) (input x s i r) t B A
      (output x s r) := by
  obtain ⟨t,l,p⟩ := load x s i c r h
  obtain ⟨u,g,z⟩ := local_call x s c r
  have e := TrackProduct.call passive blank (QueryCleanup.call x s c r)
  have k := BooleanLink.call (fun b _ => b) z e
  have d : List.length (WindowAddress.menu x s) ≤ N :=
    (SearchBounds.fits x s (w := encodeGame x) (by simp)).1
  have y : QueryCleanup.length x s r ≤ N := by
    rw [QueryCleanup.length,GameQuery.length]
    exact Nat.max_le.mpr ⟨(GameBounds.decoded (x := x) (w := encodeGame x) (by simp)).players,
      (SearchBounds.fits x s (w := encodeGame x) (by simp)).2⟩
  have pos := (bounds x s i c h).2
  have sq : 6*N+8 ≤ 2*(N+2)^2 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]
    omega
  have cube : 2*(N+2)^2 ≤ (N+2)^3 := by
    rw [Nat.pow_succ,Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  exact ⟨_,by omega,pass p k⟩

theorem semantic (h : Here x i c) {P : Fin x.states.val → Prop} (rep : Represents r P) :
    ∃ t ≤ 47*(N+2)^3, ∃ b,
      Call machine (ReadoutPrefix.limit x) (input x s i r) t b A (output x s r) ∧
      (b = true ↔ x.game.toModel.cpre (InputFormula.members c) P s) := by
  obtain ⟨t,hp,p⟩ := call x s i c r h
  exact ⟨t,hp,_,p,next_correct x c rep s⟩

end ATL.Complexity.InstructionQuery
