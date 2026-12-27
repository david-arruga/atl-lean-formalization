import ATL.Complexity.ATSReplayTotal
import ATL.Complexity.ATSStackHalt

/-! MC-011. The ordinary verifier machine has a quartic first-halt clock
on all binary words. The finite table depends on the oracle program and
its exponent. Neither depends on the supplied history or witness. -/
namespace ATL.Complexity.ATSOracleTape

open Encoding ATSStack
variable {n a : Nat} (T : Table n a) (d : Nat)

theorem Pipeline.physical_bound (N : Nat) :
    Program.elapsed N (85*(N+1)^2) ≤ 7565*(N+1)^4 := by
  have h : N+1 ≤ (N+1)^2 := Nat.le_self_pow (by decide) _
  have g : 2*max N 1 + 85*(N+1)^2 + 2 ≤ 89*(N+1)^2 := by omega
  unfold Program.elapsed
  apply Nat.le_trans (Nat.mul_le_mul_left _ g)
  rw [Nat.mul_mul_mul_comm,← Nat.pow_add]
  exact Nat.le_refl _

/-- Ordinary deterministic one-tape machine. Its transition table has
no oracle argument. A first halt is required on invalid inputs as well. -/
theorem quartic : (Pipeline.program T d).compile.DecidesWithin (language T d)
    (fun N => 7565*(N+1)^4) :=
  ((Pipeline.program T d).compile_decides (Pipeline.stack_decider T d)).mono
    Pipeline.physical_bound

theorem inP : InP (language T d) := by
  refine ⟨17,_,_,(Pipeline.program T d).compile,(quartic T d).mono ?_⟩
  intro N
  rw [show 17 = 13+4 from rfl,Nat.pow_add]
  exact Nat.mul_le_mul
    (Nat.le_trans (show 7565 ≤ 2^13 by decide) (Nat.pow_le_pow_left (by omega) _))
    (Nat.pow_le_pow_left (by omega) _)

/-- The prefix requirement now follows from physical machine simulation
for any exact SAT oracle. Only the target writer remains as a hypothesis. -/
theorem reduction_of_writer (O : Word → Bool) (sat : ATSService.Exact O)
    {L : Language} (h : DecidesWithin T O L d)
    (writer : ATSMachineTransfer.SequentialWriter) :
    HardWriter.Reduces L ATSOnWords.Holds :=
  reduction_via_replay T d O sat h (inP T d) writer

theorem adaptive {L : Language} (O : Word → Bool) (sat : ATSService.Exact O)
    (h : DecidesWithin T O L d) : ATSSequential.Verifiable L :=
  ATSDialogue.verified _ O (decides T O h) (checks T d O sat) (inP T d)

end ATL.Complexity.ATSOracleTape
