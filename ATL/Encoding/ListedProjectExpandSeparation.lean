import ATL.Encoding.ListedProjectExpandActive
import ATL.Encoding.ArrivalActiveCube
import ATL.Encoding.ArrivalMeasureSeparation

namespace ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full
open Forward Stack

theorem growth (s : State) (n : Nat) :
    (run n s).2.aux.input.length ≤ s.2.aux.input.length+n := by
  induction n generalizing s with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have stepSize : (step s).2.aux.input.length ≤ s.2.aux.input.length+1 := by
      change (Stack.update (rule s.1 (Engine.read s.2)).2.aux.input s.2.aux.input).length ≤ _
      cases (rule s.1 (Engine.read s.2)).2.aux.input <;> simp [Stack.update] <;> omega
    rw [run]
    exact Nat.le_trans (ih _) (by omega)

theorem output_le (g : Bare.Game) : (result (Bare.table g)).length ≤ duration g := by
  let d := Bare.table g
  have t := growth (boot (Bare.encode d)) (time d)
  rw [(Expand.first d).1] at t
  change (push (result d) []).length ≤ 0+time d at t
  rw [Model.length,Nat.zero_add] at t
  change (result d).length ≤ Gate.time _+1+2*time d
  omega

def exampleGame (n : Nat) := Bare.projectGame (Diagonal.game n)

theorem inputSize (n : Nat) : (Bare.bits (exampleGame n)).length = 5*n+11 := by
  have h := congrArg List.length (Bare.input (Diagonal.game n))
  rw [Bare.inputBits,List.length_append,Diagonal.input] at h
  change (Bare.bits (exampleGame n)).length + 4 = _ at h
  omega

theorem outputSize (n : Nat) :
    (n+1)^3*indexWidth (1+(n+1)) ≤ (result (Bare.table (exampleGame n))).length+4 := by
  have h := Diagonal.lower n
  rw [Wire.encode,List.length_append] at h
  exact h

/-- The diagonal obstruction survives removing the query and applies
to the elapsed time of this particular physical machine. -/
theorem no_uniform_cube (C cutoff : Nat) :
    ∃ g : Bare.Game, cutoff ≤ (Bare.bits g).length ∧ ¬ Active.Varies (Bare.attach g) ∧
      C * (Bare.bits g).length^3 < (result (Bare.table g)).length ∧
      C * (Bare.bits g).length^3 < duration g := by
  let B := C * 15^3 + 4
  let n := 2^B + cutoff + 1
  have width : B < indexWidth (1+(n+1)) := by
    apply Nat.lt_of_not_ge
    intro h
    have e := Nat.le_trans (indexWidth_fits (1+(n+1)))
      (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    unfold n at e
    omega
  have a : (Bare.bits (exampleGame n)).length ≤ 15*(n+1) := by rw [inputSize]; omega
  have b := Nat.mul_le_mul_left C (Nat.pow_le_pow_left a 3)
  rw [Nat.mul_pow,← Nat.mul_assoc,Nat.mul_comm (C * _)] at b
  have t := Nat.mul_lt_mul_of_pos_left width (Nat.pow_pos (n := 3) (show 0 < n+1 from Nat.succ_pos n))
  unfold B at t
  rw [Nat.mul_add] at t
  have e := outputSize n
  have pos := Nat.pow_pos (n := 3) (show 0 < n+1 from Nat.succ_pos n)
  have f := output_le (exampleGame n)
  refine ⟨exampleGame n,?_,Active.idle (2^B+cutoff),by omega,by omega⟩
  rw [inputSize]
  have low : cutoff ≤ n := Nat.le_trans (Nat.le_add_left cutoff (2^B)) (Nat.le_succ _)
  omega

theorem fixedSharp (n : Nat) :
    let g := Bare.projectGame (Measure.one n)
    (g.states.val+(Bare.attach g).game.transitionCount)^3 ≤ 8*duration g := by
  intro g
  have h : (g.states.val+(Bare.attach g).game.transitionCount)^3 ≤
      8*Engine.time (Bare.attach g) := Measure.fixedSharp n
  unfold duration Gate.time
  omega

end ATL.Encoding.Listed.Wire.Pull.Project.Expand.Full
