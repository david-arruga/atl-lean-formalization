import ATL.Complexity.SATFresh

/-! A persistent output track records one Boolean per original node.
Each local search sees the same prepared tape with clean address tracks. -/
namespace ATL.Complexity.SATFlags
open Encoding DecisionLink DecisionSeq TickPath SATTracks TrackProduct

abbrev space := size 0 width
abbrev out := plain 0 width
abbrev Flags := Tape 0
def blank : Flags := fun _ => .blank
def stamp (a : Flags) (i : Nat) (b : Bool) : Flags :=
  fun j => if j = i then .input b else a j

def board (a : Flags) (s : Tape 21) := tape a (SATFresh.clean s)
def put (b : Bool) : Machine 2 space where
  start := 0
  answer q := if q == 0 then none else some true
  transition _ z := ⟨1,pack (.input b : Symbol 0) (read 0 width z).2,.stay⟩

abbrev stampNode := PaintLink.choose put (lift out SATFresh.machine)
abbrev previous := lift out SATEarlier.prev
abbrev next := follow previous stampNode
abbrev machine := DecisionCycle.loop (DecisionSeq.stop space true) next

theorem write (s : Tape 21) (a : Flags) (i : Nat) (b : Bool) :
    Call (put b) i (board a s) 1 true i (board (stamp a i b) s) := by
  have eq : (put b).tick ⟨0,i,board a s⟩ = ⟨1,i,board (stamp a i b) s⟩ := by
    simp [Machine.tick,put,Motion.offset,board,tape,unpack]
    funext j
    simp only [tape,stamp]
    split <;> simp_all
  refine ⟨1,?_,rfl⟩
  rw [← eq]
  exact TickPath.step rfl

variable (x : FormulaInput)
local notation "s" => SATIndex.result x
local notation "B" => List.length (encodeFormula x)

theorem node (pos : 0 < x.players) (a : Flags) (i : Nat)
    (mi : (BitTrack.read (s i)).1 = true) :
    ∃ t ≤ SATFresh.budget B + 1,
      Call stampNode i (board a s) t true i (board (stamp a i (SATFresh.fresh x i)) s) := by
  obtain ⟨t,le,run⟩ := SATFresh.call x pos i mi
  exact ⟨_,Nat.add_le_add_right le _,PaintLink.call put (TrackProduct.call out a run)
    (write s a i _)⟩

theorem move (a : Flags) {i j : Int} {t : Nat} {b : Bool}
    (h : Call PreviousMark.machine i s t b j s) :
    Call previous i (board a s) t b j (board a s) :=
  TrackProduct.call out a (working SATPins.empty
    (TrackProduct.call (plain 16 21) (SATPins.tags SATPins.empty) h))

def fill (a : Flags) : List Nat → Flags
  | [] => a
  | j :: js => fill (stamp a j (SATFresh.fresh x j)) js

def price (n : Nat) := SATFresh.budget n + n + 6

theorem sweep (pos : 0 < x.players) (js : List Nat) (i : Nat) (a : Flags)
    (le : i ≤ B) (h : RemainingMarks.Pending s i js) :
    ∃ t ≤ (js.length+1)*price B,
      Call machine i (board a s) t true (-3) (board (fill x a js) s) := by
  induction js generalizing i a with
  | nil =>
    have last := fail stampNode (move x a (RemainingMarks.done h))
    have endRun := DecisionCycle.done (stopped _ _ true) last
    exact ⟨_,by simp [price]; omega,endRun⟩
  | cons j js ih =>
    obtain ⟨prev,rest,lt⟩ := RemainingMarks.step h
    have m := (h.exactMarks j (by omega) (by omega)).mpr ⟨j,by simp,rfl⟩
    obtain ⟨t,ht,writeNode⟩ := node x pos a j m
    have hit := pass (move x a prev) writeNode
    obtain ⟨u,hu,tail⟩ := ih j (stamp a j (SATFresh.fresh x j)) (by omega) rest
    have run := DecisionCycle.again (stopped _ _ true) hit tail
    refine ⟨_,?_,run⟩
    rw [List.length_cons,Nat.succ_mul]
    unfold price at hu ⊢
    omega

end ATL.Complexity.SATFlags
