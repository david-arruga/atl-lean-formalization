import ATL.Complexity.LabelPhase

namespace ATL.Complexity.LabelFetch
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
open PathEmbedding FetchControl

theorem call (z : RegionProgram.State) (l : z.row ≤ b.size) :
    Embeds (PrefixFetch.cpu b z.row) A (L) (B) (fun v => .base (.read z v)) where
  live _ _ := rfl
  legal v live ok := ⟨Nat.le_add_right ..,(FetchMachine.call d t m u b z l).legal v live ok⟩
  tick v live := by
    have e := (FetchMachine.call d t m u b z l).tick v live
    rw [← e]
    obtain ⟨pc,f,w⟩ := v
    cases pc <;> first | rfl | contradiction

def dest (z : RegionProgram.State) (o : Op k p) : LabelSchedule.State k q :=
  match o with
  | .atom atom => .atom z atom.val (LabelCode.start z labels)
  | _ => .base (encode (MenuSchedule.dispatch d m u z o))

theorem decoded (z : RegionProgram.State) (j : Nat) (o : Op k p) (h : Cell b j o) :
    (A).tick (.base (.read z ⟨.ready,⟨j,0,0,0,0,b.tags j,b.data j⟩,(PrefixFetch.start b).m⟩)) = dest d m u labels z o := by
  simp only [LabelSchedule.machine,LabelSchedule.tick,h.1,h.2.1]
  have e := FetchControl.decoded d m u b z j o h
  rw [h.1,h.2.1] at e
  cases o <;> first | rfl | exact congrArg LabelSchedule.State.base e

include fit matchCode

theorem fetch (z : RegionProgram.State) (ok : (I).legal (J) (.fetch z))
    (lt : z.row < os.size) :
    Path A (B) (.base (.fetch z)) 7 (dest d m u labels z os[z.row]) := by
  have sm : z.row < b.size := by rw [matchCode.1]; exact lt
  have r := FetchStep.legal d t m u b a os fit matchCode _ ok
  have le : b.size ≤ L := by unfold FetchMachine.limit NextScheduler.bound; omega
  have pB : p ≤ L := by unfold FetchMachine.limit; omega
  have kb : k ≤ L := by unfold FetchMachine.limit NextScheduler.bound; omega
  have five : 5 ≤ L := by unfold FetchMachine.limit; omega
  have c := matchCode.2 z.row lt
  have read := PrefixFetch.live b z.row sm le pB five c
  have l := Nat.le_of_lt sm
  refine .step rfl ⟨Nat.le_add_right ..,r⟩
    (join (m := 1) (liftPath (call d t m u b labels z l) read)
    (.step rfl ⟨Nat.le_add_right ..,l,le,pB,kb,five,by intro w; contradiction⟩ ?_))
  rw [← decoded d t m u b labels z _ _ c]
  exact .refl _

theorem exit (z : RegionProgram.State) (ok : (I).legal (J) (.fetch z))
    (eq : z.row = os.size) :
    Path A (B) (.base (.fetch z)) 3 (.base (.done z)) := by
  have l : z.row = b.size := eq.trans matchCode.1.symm
  have r := FetchStep.legal d t m u b a os fit matchCode _ ok
  have le : b.size ≤ L := by unfold FetchMachine.limit NextScheduler.bound; omega
  have pB : p ≤ L := by unfold FetchMachine.limit; omega
  have kb : k ≤ L := by unfold FetchMachine.limit NextScheduler.bound; omega
  have five : 5 ≤ L := by unfold FetchMachine.limit; omega
  have read := PrefixFetch.terminal b z.row l le
  exact .step rfl ⟨Nat.le_add_right ..,r⟩
    (join (m := 1) (liftPath (call d t m u b labels z (Nat.le_of_eq l)) read)
    (.step rfl ⟨Nat.le_add_right ..,Nat.le_of_eq l,le,pB,kb,five,by intro w; contradiction⟩ (.refl _)))

end ATL.Complexity.LabelFetch
