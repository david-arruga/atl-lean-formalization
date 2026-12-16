import ATL.Complexity.FrozenTrack

/-! A left-to-right replacement of exactly one top frame or the entire
stack. The live pass is charged including its stopping observation. -/
namespace ATL.Complexity.FrozenSweep
open Encoding RegionPass DecisionLink TickPath TrackProduct TransportMotion
variable (x : GameInput) (i : Nat) (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val
local notation "L" => ReportSource.start x r st
local notation "D" => List.length (RegionTape.cells (r :: st))
local notation "N" => List.length (encodeGame x)


open FrozenTrack
def machine (whole : Bool) (f : FrozenTrack.Cell → FrozenTrack.Cell) : Machine 2 width where
  start := 0
  answer p := if p == 1 then some true else none
  transition _ z := if source z == (if whole then .blank else RegionTape.sep) then
    ⟨1,z,.stay⟩ else ⟨0,f z,.right⟩

def mix (u v : Tape width) (k : Int) : Tape width := fun j => if j < k then v j else u j

variable (whole : Bool) (f : FrozenTrack.Cell → FrozenTrack.Cell) (u v : Tape width) (j : Int)
theorem run (n : Nat)
    (step : ∀ k, j ≤ k → k < j+n →
      source (u k) ≠ (if whole then .blank else RegionTape.sep) ∧ f (u k) = v k) :
    Path (machine whole f) ⟨0,j,mix u v j⟩ n ⟨0,j+n,mix u v (j+n)⟩ := by
  induction n with
  | zero => simp; exact .refl _
  | succ n ih =>
    have a := ih (fun k l h => step k l (by omega))
    obtain ⟨p,q⟩ := step (j+n) (by omega) (by omega)
    rw [show j+((n+1 : Nat) : Int) = j+n+1 by omega]
    refine join a ?_
    apply write (m := .right) rfl
    · simp [mix,machine,p,q,show j+n < j+n+1 by omega]
    · intro k ne
      simp only [mix,show k < j+n+1 ↔ k < j+n by omega]

theorem call (n : Nat)
    (step : ∀ k, j ≤ k → k < j+n →
      source (u k) ≠ (if whole then .blank else RegionTape.sep) ∧ f (u k) = v k)
    (last : source (u (j+n)) = (if whole then .blank else RegionTape.sep))
    (same : ∀ k, k < j ∨ j+n ≤ k → v k = u k) :
    Call (machine whole f) j u (n+1) true (j+n) v := by
  have a := run whole f u v j n step
  have lo : mix u v j = u := by
    funext k; unfold mix; split
    · exact same k (.inl (by assumption))
    · rfl
  have hi : mix u v (j+n) = v := by
    funext k; unfold mix; split
    · rfl
    · exact (same k (.inr (by omega))).symm
  rw [lo,hi] at a
  have b : Path (machine whole f) ⟨0,j+n,v⟩ 1 ⟨1,j+n+Motion.stay.offset,v⟩ := by
    apply InputCursor.unchanged rfl rfl
    simp [machine,same (j+n) (.inr (by omega)),last]
  rw [show j+n+Motion.stay.offset = j+n by simp [Motion.offset]] at b
  exact ⟨1,join a b,rfl⟩

abbrev trip := DecisionSeq.follow (lift view BufferTrip.enter)
  (DecisionSeq.follow (machine whole f) (lift view BufferTrip.home))

theorem framed (h : i < N) (t : Report Q) (a b : Tape 21) (n : Nat) (le : L+n ≤ i)
    (p : Call (machine whole f) L (tape a (pin x i (r :: st))) (n+1) true (L+n)
      (tape b (pin x i (t :: st)))) :
    Call (trip whole f) i (tape a (RegionSweep.layout x (r :: st))) (2*i+2*D+10) true i
      (tape b (RegionSweep.layout x (t :: st))) := by
  have g := DecisionSeq.pass (enter x i r st a h)
    (DecisionSeq.pass p (leave x i t st b (L+n) le))
  rw [show i+D+5+(n+1+(((i : Int)-(L+n)).toNat+1)) = 2*i+2*D+10 by
    unfold ReportSource.start RegionTape.origin at *; omega] at g
  exact g

end ATL.Complexity.FrozenSweep
