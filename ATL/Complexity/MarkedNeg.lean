import ATL.Complexity.StackTrip
import ATL.Complexity.StackDriver

/-! The negation handler starts and ends at the indexed tag, not
at a supplied vector. Its tape effect is the semantic stack step. -/
namespace ATL.Complexity.MarkedNeg
open Encoding Instructions RegionPass RegionTape ProgramIndex DecisionLink

def project (s : Tape 21) : Tape 9 := fun i => (BitTrack.read (s i)).2

variable (x : GameInput)
local notation "Stack" => List (Report x.states.val)

theorem cursor (st : Stack) (j : Nat) (lt : j ≤ (encodeGame x).length) :
    InputCursor.At (project (layout x st)) j ((encodeGame x).drop j) := by
  have a := InputCursor.start 9 (encodeGame x)
  rw [← List.take_append_drop j (encodeGame x)] at a
  have h := InputCursor.skip ((encodeGame x).take j) a
  rw [List.take_append_drop,List.length_take,Nat.min_eq_left lt,Int.zero_add] at h
  intro i le
  rw [project,layout,keep _ _ _ (by omega),← Int.natCast_add,ProgramMarks.unchanged,
    Int.natCast_add]
  exact h i le

theorem bit (j : Nat) (mem : j ∈ startsAt x) (b : Bool) (w : Word)
    (e : (encodeGame x).drop j = b :: w) :
    result x j = BitTrack.pack true (.input b) := by
  have lt := (RemainingMarks.initial x).below j (List.mem_reverse.mpr mem)
  have a := cursor x [] j (by omega)
  rw [e] at a
  have h : (BitTrack.read (result x j)).2 = .input b := InputCursor.head a
  obtain ⟨z,p⟩ := ReturnMark.marked x j mem
  rw [p,BitTrack.unpack] at h
  rw [p,show z = b by simpa using h]

abbrev machine := StackTrip.trip false StackNeg.machine
def cost (n : Nat) := 2*(n*(n+1))+2*n+11

theorem exactTime (j : Nat) (mem : j ∈ startsAt x) (w : Word)
    (e : (encodeGame x).drop j = put (Op.neg (k := x.players.val) (p := x.atoms.val)) w)
    (r : Report x.states.val) (st : Stack) :
    Call machine j (layout x (r :: st)) (2*(cells (r :: st)).length+3+2*j+8)
      true j (layout x (RegionEval.neg r :: st)) := by
  have lt := (RemainingMarks.initial x).below j (List.mem_reverse.mpr mem)
  have b := bit x j mem false (false :: true :: w) e
  exact StackTrip.roundTrip x j (cells (r :: st)) (ys := cells (RegionEval.neg r :: st))
    false lt b (StackNeg.call (ReturnMark.park x j) r st (ReturnMark.clearPark x j))

theorem handles : StackDriver.Handles machine x .neg (cost (encodeGame x).length) := by
  intro j mem w e st out room step
  cases st with
  | nil => contradiction
  | cons r st =>
    cases step
    have cap := footprint x (r :: st) (Nat.le_of_lt room)
    have lt := (RemainingMarks.initial x).below j (List.mem_reverse.mpr mem)
    exact ⟨_,by unfold cost; omega,exactTime x j mem w e r st⟩

end ATL.Complexity.MarkedNeg
