import ATL.Complexity.ATSReplaySetupWriter

/-! The setup track contents are physical transducer outputs, including
the empty word and degree zero. The remaining two recipes use the
existing compiler outputs byte for byte. Their stack implementations
are explicit hypotheses, independent of the setup. -/
namespace ATL.Complexity.ATSOracleTape.Setup
open Encoding ATSStack

theorem dimension (s k j : Nat) (a : Axis) :
    HardWriter.Timed (bytes s k j (fun w p z H => values w p z H a)) := by
  apply (program s k j).timed (port a) id (degree s k j)
  intro w
  refine ⟨_,Nat.le_refl _,true,(prepared s k j w).1,?_⟩
  rw [Program.project,List.map_id,(prepared s k j w).2 a]
  rfl

theorem unary (e : Nat) :
    HardWriter.Timed (fun w => List.replicate ((w.length+2)^e) true) :=
  dimension 0 0 e .horizon

variable {n a : Nat} (M : Machine n a)

def sequential : Recipe := fun w p z H =>
  if h : 0 < p then (ATSSequential.build M H p z w h).out else []

def bounded : Recipe := fun w _ z H => (ATSVerifier.Family.Bounded.gameWord M H z w).out

theorem sequential_bytes (s k j : Nat) (w : Word) :
    bytes s k j (sequential M) w = (ATSSequential.write M s k j w).out := by
  rw [ATSSequential.write_eq,bytes,sequential]
  rw [dif_pos (Nat.pow_pos (by omega))]
  rfl

theorem bounded_bytes (k j : Nat) (w : Word) :
    bytes 0 k j (bounded M) w = (ATSVerifier.Family.Bounded.write M k j w).out := by
  simp only [ATSVerifier.Family.Bounded.write,ATSVerifier.Family.prepare_eq]
  rfl

theorem sequential_writer
    (h : ∀ {n a : Nat} (M : Machine n a) (s k d : Nat),
      Suffix s k (ATSSequential.exponent s k d) (sequential M)) :
    ATSMachineTransfer.SequentialWriter := by
  intro n a T s k d
  rw [← funext (sequential_bytes T s k (ATSSequential.exponent s k d))]
  exact (h T s k d).timed

theorem bounded_writer
    (h : ∀ {n a : Nat} (M : Machine n a) (k d : Nat),
      Suffix 0 k (ATSVerifier.Family.exponent k d) (bounded M)) :
    ATSMachineTransfer.BoundedWriter := by
  intro n a T k d
  rw [← funext (bounded_bytes T k (ATSVerifier.Family.exponent k d))]
  exact (h T k d).timed

end ATL.Complexity.ATSOracleTape.Setup
