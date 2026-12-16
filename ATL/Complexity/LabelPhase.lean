import ATL.Complexity.LabelSchedule

/-! A trace between dispatch and the next fetch cannot reach a
second operand read. Use three ordered phases per formula row. -/
namespace ATL.Complexity.LabelPhase
open Encoding PrefixImage SharedTable WordPath IndexMemory
variable {k q p : Nat} (d : Dense k q p) (t : MenuBanks.Table)
  (m : Nat) (u : IndexKernel.Input) (b : Image) (labels : Bank)
local notation "A" => LabelSchedule.machine d t m u b labels
local notation "B" => LabelSchedule.limit k q p m b.size
local notation "R" => FetchMachine.machine d t m u b
local notation "L" => FetchMachine.limit k q p m b.size
open FetchControl (State)

def phase : State k q → Nat
  | .fetch s => 3*s.row
  | .read s _ => 3*s.row+1
  | .writing s .. | .running s .. | .point s .. | .done s => 3*s.row+2

theorem dispatch (s : RegionProgram.State) (tag data : Nat) :
    phase (FetchControl.dispatch d m u b s tag data) = 3*s.row+2 := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 | _+5 => rfl

theorem mono (z : State k q) : phase z ≤ phase ((R).tick z) := by
  cases z with
  | fetch s => exact Nat.le_succ _
  | done s => exact Nat.le_refl _
  | read s r =>
    rw [FetchMachine.machine]; dsimp only [FetchMachine.tick]
    split
    · cases r.pc <;> first | exact Nat.le_succ _ | rw [dispatch]; exact Nat.le_succ _
    · exact Nat.le_refl _
  | writing s a mode v => cases v <;> exact Nat.le_refl _
  | running s y mode r =>
    simp only [FetchMachine.machine,FetchMachine.tick]
    split <;> simp only [phase,NextScheduler.resume] <;> omega
  | point s kind r =>
    simp only [FetchMachine.machine,FetchMachine.tick]
    split <;> simp only [phase,NextScheduler.resume] <;> omega

theorem ordered {x y : State k q} {n : Nat} (h : Path R (L) x n y) :
    phase x ≤ phase y := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ _ _ ih => exact Nat.le_trans (mono d t m u b _) ih

theorem body {x y : State k q} {n i : Nat} (h : Path R (L) x n y)
    (lo : 3*i+2 ≤ phase x) (hi : phase y ≤ 3*i+3) :
    Path A (B) (.base x) n (.base y) := by
  induction h with
  | refl => exact .refl _
  | @step z y n live ok rest ih =>
    have sm := mono d t m u b z
    have le := ordered d t m u b rest
    have upper := Nat.le_trans sm (Nat.le_trans le hi)
    have tick : (A).tick (.base z) = .base ((R).tick z) := by
      cases z <;> first | rfl | (simp only [phase] at lo upper; omega)
    refine .step (by cases z <;> first | rfl | contradiction)
      ⟨Nat.le_add_right ..,ok⟩ ?_
    rw [tick]
    exact ih (by omega) hi

end ATL.Complexity.LabelPhase
