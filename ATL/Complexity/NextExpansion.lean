import ATL.Complexity.NextTransfer

/-! Simulate each scheduled instruction. X now takes actual writer
and word-machine transitions. The other cases are still atomic. -/
namespace ATL.Complexity.NextExpansion
open Encoding EndpointDirectory SharedTable WordPath
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "D" => pack (spec x)
variable (u : IndexKernel.Input)
open NextScheduler PathEmbedding
open Instructions (Op)
variable (os : Array (Op x.players.val x.atoms.val))
local notation "A" => machine D M u os
local notation "B" => bound K Q M os.size
local notation "R" => RegionProgram.machine D M u os
local notation "L" => os.size*Q+os.size

theorem single (s : RegionProgram.State) (bits : RegionHistory.Bits Q s)
    (ok : (R).legal (L) s) :
    ∃ n ≤ 148*M+22, Path A (B) (.fetch s) n (.fetch ((R).tick s)) := by
  have lt : s.row < os.size := ok.1
  have go (o : Op K x.atoms.val) (eq : os[s.row] = o) :
      ∃ n ≤ 148*M+21, Path A (B) (branch D M u s o) n
        (.fetch (resume s (RegionInstruction.step D M u s.row s.mem o))) := by
    cases o with
    | «next» c =>
      have ar := ok.2.2.2.1 lt
      rw [eq] at ar
      change 1 ≤ s.mem.top at ar
      exact NextTransfer.transfer x u os s c
        ⟨lt,ok.2.2.1,ar,ok.2.2.2.2 _ (by omega),bits⟩
    | _ => exact ⟨0,Nat.zero_le _,.refl _⟩
  obtain ⟨n,k,t⟩ := go _ rfl
  refine ⟨n+1,by omega,.step rfl ⟨Nat.le_of_lt lt,by unfold bound; omega,fun _ => ok⟩ ?_⟩
  simp only [machine,tick,RegionProgram.machine,dif_pos lt]
  exact t

theorem path {s y : RegionProgram.State} {d : Nat} (p : Path R (L) s d y)
    (bits : RegionHistory.Bits Q s) :
    ∃ n ≤ (148*M+22)*d, Path A (B) (.fetch s) n (.fetch y) := by
  induction p with
  | refl => exact ⟨0,Nat.zero_le _,.refl _⟩
  | @step z y n live ok _ ih =>
    obtain ⟨k,h,t⟩ := single x u os z bits ok
    have e : Path R (L) z 1 ((R).tick z) := .step live ok (.refl _)
    obtain ⟨r,l,p⟩ := ih (RegionHistory.preserved _ _ _ _ e bits)
    exact ⟨k+r,by rw [Nat.mul_succ]; omega,join t p⟩

end ATL.Complexity.NextExpansion
