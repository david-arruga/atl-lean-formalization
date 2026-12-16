import ATL.Complexity.FetchStep

/-! A live instruction adds six ticks. The final exhausted fetch
adds two. The potential is constant across all graph and point calls. -/
namespace ATL.Complexity.FetchTrace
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

def credit : IndexedScheduler.State k q → Nat
  | .fetch z => 6*z.row
  | .done z => 6*z.row+2
  | .writing z .. | .running z .. | .point z .. => 6*z.row+6

theorem dispatch (z : RegionProgram.State) (o : Op k p) :
    credit (MenuSchedule.dispatch d m u z o) = 6*z.row+6 := by cases o <;> rfl

include h e

theorem step (r : IndexedScheduler.State k q) (live : (R).halt r = false)
    (ok : (R).legal (L) r) :
    ∃ j, Path A (B) (encode r) j (encode ((R).tick r)) ∧
      j+credit r = 1+credit ((R).tick r) := by
  have eq : (R).tick = MenuSchedule.tick d t m u os :=
    (MenuSchedule.same d t m u os h).symm
  have w := FetchStep.legal d t m u b a os h e r ok
  cases r with
  | done => contradiction
  | fetch z =>
    refine ⟨_,FetchStep.fetch d t m u b a os h e z ok,?_⟩
    rw [eq,MenuSchedule.tick]
    by_cases g : z.row < os.size
    · rw [if_pos g,dif_pos g,dispatch,credit]; omega
    · rw [if_neg g,dif_neg g,credit,credit]; omega
  | writing z c mode v =>
    rw [eq]
    refine ⟨1,.step rfl w ?_,?_⟩
    · cases v <;> exact .refl _
    · cases v <;> simp [MenuSchedule.tick,credit,Nat.add_comm]
  | running z y mode v =>
    rw [eq]
    refine ⟨1,.step rfl w ?_,?_⟩
    · simp only [machine,tick,encode,MenuSchedule.tick]
      split <;> exact .refl _
    · rw [MenuSchedule.tick]
      split <;> simp only [credit,NextScheduler.resume] <;> omega
  | point z kind v =>
    rw [eq]
    refine ⟨1,.step rfl w ?_,?_⟩
    · simp only [machine,tick,encode,MenuSchedule.tick]
      split <;> exact .refl _
    · rw [MenuSchedule.tick]
      split <;> simp only [credit,NextScheduler.resume] <;> omega

theorem path {s y : IndexedScheduler.State k q} {n : Nat}
    (p : Path R (L) s n y) :
    ∃ j, Path A (B) (encode s) j (encode y) ∧ j+credit s = n+credit y := by
  induction p with
  | refl => exact ⟨0,.refl _,rfl⟩
  | @step z y n live ok _ ih =>
    obtain ⟨i,r,l⟩ := step d t m u b a os h e z live ok
    obtain ⟨j,v,f⟩ := ih
    exact ⟨i+j,join r v,by omega⟩

end ATL.Complexity.FetchTrace
