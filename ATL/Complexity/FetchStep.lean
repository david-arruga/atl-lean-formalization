import ATL.Complexity.FetchMachine

namespace ATL.Complexity.FetchStep
open Encoding PrefixImage SharedTable WordPath FetchControl FetchMachine
open Instructions (Op)
variable {k q p : Nat} (d : Dense k q p) (t : MenuBanks.Table)
  (m : Nat) (u : IndexKernel.Input) (b : Image)
variable (a : EndpointDirectory.Data q p) (os : Array (Op k p))
  (h : MenuPorts.Matches d t a) (e : Matches b os)
local notation "A" => machine d t m u b
local notation "B" => limit k q p m b.size
local notation "R" => IndexedScheduler.machine a m u os
local notation "L" => NextScheduler.bound k q m os.size
open PathEmbedding
include h e

theorem legal (r : IndexedScheduler.State k q) (ok : (R).legal (L) r) :
    (A).legal (B) (encode r) := by
  have v : NextScheduler.bound k q m b.size ≤ B := by unfold limit; omega
  rw [← e.1] at ok
  cases r <;> exact ⟨a,os,_,h,e,rfl,v,ok⟩

theorem fetch (z : RegionProgram.State) (ok : (R).legal (L) (.fetch z)) :
    let n := if z.row < os.size then 7 else 3
    Path A (B) (.fetch z) n (encode ((R).tick (.fetch z))) := by
  have l : z.row ≤ b.size := by rw [e.1]; exact ok.1
  have r := legal d t m u b a os h e _ ok
  have le : b.size ≤ B := by unfold limit NextScheduler.bound; omega
  have pB : p ≤ B := by unfold limit; omega
  have kb : k ≤ B := by unfold limit NextScheduler.bound; omega
  have five : 5 ≤ B := by unfold limit; omega
  have eq : (R).tick = MenuSchedule.tick d t m u os :=
    (MenuSchedule.same d t m u os h).symm
  rw [eq,MenuSchedule.tick]
  by_cases lt : z.row < os.size
  · have c := e.2 z.row lt
    have read := PrefixFetch.live b z.row (by rw [e.1]; exact lt) le pB five c
    rw [if_pos lt,dif_pos lt]
    refine .step rfl r (join (m := 1) (liftPath (call d t m u b z l) read)
      (.step rfl ⟨l,le,pB,kb,five,by intro w; contradiction⟩ ?_))
    rw [← decoded d m u b z _ _ c]
    exact .refl _
  · have read := PrefixFetch.terminal b z.row (by have := e.1; omega) le
    rw [if_neg lt,dif_neg lt]
    exact .step rfl r (join (m := 1) (liftPath (call d t m u b z l) read)
      (.step rfl ⟨l,le,pB,kb,five,by intro w; contradiction⟩ (.refl _)))

end ATL.Complexity.FetchStep
