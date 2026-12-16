import ATL.Complexity.LabelAtom

/-! Between issue and return the non-atomic branches take exactly
the old path. A phase argument excludes an intervening fetch. -/
namespace ATL.Complexity.LabelBody
open Encoding PrefixImage SharedTable WordPath IndexMemory
variable {k q p : Nat} (d : Dense k q p) (t : MenuBanks.Table)
  (m : Nat) (u : IndexKernel.Input) (b : Image) (labels : Bank)
local notation "A" => LabelSchedule.machine d t m u b labels
local notation "B" => LabelSchedule.limit k q p m b.size
local notation "R" => FetchMachine.machine d t m u b
local notation "L" => FetchMachine.limit k q p m b.size
open Instructions (Op)
variable (a : EndpointDirectory.Data q p) (os : Array (Op k p))
  (fit : MenuPorts.Matches d t a) (matchCode : Matches b os)
local notation "I" => IndexedScheduler.machine a m u os
local notation "J" => NextScheduler.bound k q m os.size
variable (s : RegionProgram.State)
local notation "endRow" => fun o => NextScheduler.resume s (RegionInstruction.step a m u s.row s.mem o)
local notation "H" => Machine.legal (RegionProgram.machine a m u os) (os.size*q+os.size) s
open FetchControl (encode)
include matchCode fit

theorem same (o : Op k p) (ne : tag o ≠ 0) {n : Nat}
    (path : Path I (J) (IndexedScheduler.dispatch a m u s o) n (.fetch (endRow o))) :
    Path A (B) (LabelFetch.dest d m u labels s o) n (.base (.fetch (endRow o))) := by
  obtain ⟨j,r,c⟩ := FetchTrace.path d t m u b a os fit matchCode path
  rw [← MenuSchedule.dispatch_eq d t m u fit] at r c
  rw [FetchTrace.dispatch,FetchTrace.credit] at c
  change j+(6*s.row+6) = n+6*(s.row+1) at c
  rw [show j = n by omega] at r
  have g : LabelPhase.phase (encode (MenuSchedule.dispatch d m u s o)) = 3*s.row+2 := by
    cases o <;> rfl
  have e : LabelFetch.dest d m u labels s o = .base (encode (MenuSchedule.dispatch d m u s o)) := by
    cases o <;> first | rfl | exact False.elim (ne rfl)
  rw [e]
  apply LabelPhase.body d t m u b labels (i := s.row) r (Nat.le_of_eq g.symm)
  change 3*(s.row+1) ≤ 3*s.row+3
  omega

omit matchCode fit in
theorem tail {α : Type} {z y : α} {g : Machine α} {l n : Nat}
    (p : Path g l z n y) (ne : z ≠ y) :
    ∃ j, n = j+1 ∧ Path g l (g.tick z) j y := by
  cases p with
  | refl => exact False.elim (ne rfl)
  | step _ _ h => exact ⟨_,rfl,h⟩

end ATL.Complexity.LabelBody
