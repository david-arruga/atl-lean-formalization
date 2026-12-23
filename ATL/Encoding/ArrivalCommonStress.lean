import ATL.Encoding.ArrivalCommonTranslation

/-! Distinguish the cost of the new schedule, the stronger estimate
in the source proof and the price of materializing a different layout.
The lower bounds are implementation-specific. -/
namespace ATL.Encoding.Listed.Forward.Common.Pipeline
open Wire.Pull.Project.Expand

def single (n : Nat) := Bare.projectGame (Measure.one n)

theorem inputSize (n : Nat) : N (single n) = 2*(n+1)+9 := by
  have g := congrArg List.length (Bare.input (Measure.one n))
  rw [Bare.inputBits,List.length_append,encodeGame_length] at g
  change N (single n) + 4 = 2+2+2+1+((List.finRange 1).map fun s =>
    ((Measure.one n).rows s).size).sum + 4 at g
  rw [List.finRange_succ] at g
  change N (single n) + 4 = 2+2+2+1+(((Measure.one n).rows (0 : Fin 1)).size+0)+4 at g
  rw [GameRow.size] at g
  change N (single n) + 4 = 2+2+2+1+(1+((n+1)+1+0)+(1*(n+1))*1+0)+4 at g
  omega

theorem lower (n : Nat) : 2*(n+1)^3 ≤ time (single n) := by
  have h : (n+1)^3 ≤ Engine.time (Bare.attach (single n)) := Measure.sharp n
  unfold time Gate.time
  omega

theorem sharp (n : Nat) :
    N (single n)^3 ≤ 11^3 * time (single n) ∧
    time (single n) ≤ 1312 * N (single n)^3 := by
  refine ⟨?_,input_cubic _⟩
  have h : N (single n) ≤ 11*(n+1) := by rw [inputSize]; omega
  apply Nat.le_trans (Nat.pow_le_pow_left h 3)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (by have := lower n; omega)

theorem stress (C cutoff : Nat) :
    ∃ g : Bare.Game, g.players.val = 1 ∧ g.atoms.val = 1 ∧ g.states.val = 1 ∧
      cutoff ≤ N g ∧ cutoff < (Bare.attach g).game.transitionCount ∧
      C * g.states.val^2 * (Bare.attach g).game.transitionCount < time g := by
  let n := C+cutoff
  refine ⟨single n,rfl,rfl,rfl,?_,?_,?_⟩
  · rw [inputSize]; unfold n; omega
  · change cutoff < (Measure.one n).game.transitionCount
    rw [Measure.count]; unfold n; omega
  · change C*1*(Measure.one n).game.transitionCount < _
    rw [Nat.mul_one,Measure.count]
    have a : C < (n+1)^2 := by
      rw [Nat.pow_two]
      exact Nat.lt_of_lt_of_le (by unfold n; omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
    have b := Nat.mul_lt_mul_of_pos_right a (Nat.succ_pos n)
    rw [← Nat.pow_succ] at b
    change C*(n+1) < (n+1)^3 at b
    have := lower n
    omega

/-- On the same input even writing the literal bits can exceed any fixed
multiple of the whole compact construction, including its initial stage. -/
theorem gap (C cutoff : Nat) :
    ∃ g : Bare.Game, cutoff ≤ N g ∧ ¬ Active.Varies (Bare.attach g) ∧
      restore (compact g) = Bare.table g ∧
      C * time g < (result (Bare.table g)).length ∧ C * time g < Full.duration g := by
  obtain ⟨g,h,b,o,t⟩ := Full.no_uniform_cube (C*1312) cutoff
  have a := Nat.mul_le_mul_left C (input_cubic g)
  rw [← Nat.mul_assoc] at a
  exact ⟨g,h,b,exact_table g,Nat.lt_of_le_of_lt a o,Nat.lt_of_le_of_lt a t⟩

end ATL.Encoding.Listed.Forward.Common.Pipeline
