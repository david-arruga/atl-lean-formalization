import ATL.Complexity.LabelFetch

namespace ATL.Complexity.LabelAtom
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
open PathEmbedding
variable (i : Fin p) (h : LabelBank.Holds a.labels labels)
local notation "O" => Op.atom (k := k) i
include h

theorem prior (ok : H) :
    Path I (J) (IndexedScheduler.dispatch a m u s O) (5*q+6+1) (.fetch (endRow O)) := by
  obtain ⟨z,r,stop,g⟩ := LabelCall.call a m u os s labels i false h ok
  have l : s.row < os.size := ok.1
  have w := liftPath (IndexedScheduler.point a m u os s .atom l) r
  refine join w (.step rfl ⟨by unfold BooleanDispatch.limit NextScheduler.bound; omega,l,?_⟩ ?_)
  · intro j; change (BooleanCode.cpu (BooleanDispatch.args q s) .atom).halt z = true at stop
    rw [stop] at j; contradiction
  · change (BooleanCode.cpu (BooleanDispatch.args q s) .atom).halt z = true at stop
    simp only [IndexedScheduler.machine,IndexedScheduler.tick,stop,if_true,g]
    exact .refl _

include matchCode

theorem current (ok : H) :
    Path A (B) (.atom s i.val (LabelCode.start s labels)) (7*q+6+1)
      (.base (.fetch (endRow O))) := by
  obtain ⟨z,r,stop,g⟩ := LabelCall.call a m u os s labels i true h ok
  rw [← matchCode.1] at r
  have w := liftPath (LabelSchedule.call d t m u b labels s i) r
  refine join w (.step rfl ⟨i.isLt,LabelSchedule.cap m b,?_⟩ ?_)
  · intro j; rw [stop] at j; contradiction
  · simp only [LabelSchedule.machine,LabelSchedule.tick,stop,if_true,g]
    exact .refl _

end ATL.Complexity.LabelAtom
