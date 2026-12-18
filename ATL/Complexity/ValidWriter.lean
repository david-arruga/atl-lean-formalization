import ATL.Complexity.ValidTarget

/-! A fixed three-bit output at the start of the payload leaves the
work tape and the later routines unchanged. -/
namespace ATL.Complexity.ValidWriter
open Encoding Transducer HardAtomPrint HardLiveAtom HardDeadlineWord HardRowBank
open Adjacent RegisterAccess OutputLoop HardDouble HardAtomSpace
variable {n a : Nat} (r : Nat)

def start (n a c k : Nat) :=
  (FixedStart.machine r n a c k).chain
    (HardCompose.before HardDeadline.negBits (HardDeadlineMachine.program n a k)).runOn

def machine (M : Machine n a) (c k : Nat) :=
  let guard := (start r n a c k).chain (FixedRows.program r M k).runOn
  let rows := (HardRowStart.grow guard).chain (HardSeedMachine.program M k).runOn
  rows.chain (FixedWriter.program r M k).runOn

theorem prepared (n a k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let T := start r n a c k
      Room n a k c w ∧
      ∃ d, T.FirstHalt w d ∧ T.output w d = ValidTarget.first r n a k w ∧
        (T.run w d).input = 0 ∧ (T.run w d).head = offset c 5 w ∧
        Bank c k w (T.run w d).tape 0 ∧ T.space w d ≤ offset c 6 w := by
  obtain ⟨c,all⟩ := FixedStart.prepared r n a k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨room,b,h,o,i,p,s,l⟩ := all w
  have run := seq_run (literal_run 0 _ _ lead) (seq_run (HardDeadline.run room 0 s)
    (literal_run 0 _ _ HardDeadline.negBits))
  rw [← List.append_assoc] at run
  exact ⟨room,HardDeadlineMachine.append h o i p s l
    (seq_run (literal_run 0 _ _ HardDeadline.negBits) run)⟩

theorem complete (M : Machine n a) (k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let T := machine r M c k
      ∃ d, T.FirstHalt w d ∧ T.output w d = ValidTarget.target r M k w ∧
        T.space w d ≤ offset c 8 w := by
  obtain ⟨c,all⟩ := prepared r n a k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨room,b,h,o,i,p,s,l⟩ := all w
  obtain ⟨_,h₁,o₁,i₁,p₁,s₁,l₁⟩ :=
    HardDeadlineMachine.append h o i p s l (FixedRows.run r M room 0 s)
  obtain ⟨_,h₂,o₂,i₂,p₂,s₂,l₂⟩ := HardRowStart.allocate h₁ o₁ i₁ p₁ s₁ l₁
  obtain ⟨_,h₃,o₃,i₃,p₃,s₃,l₃⟩ := HardSeedMachine.append h₂ o₂ i₂ p₂ s₂ l₂
    (seq_run (HardSeedPrint.run room s₂ M) (literal_run 0 _ _ HardDeadline.negBits))
  obtain ⟨d,halt,out,_,_,_,bound⟩ :=
    HardSeedMachine.append h₃ o₃ i₃ p₃ s₃ l₃ (FixedWriter.suffix r room s₃ M)
  rw [ValidTarget.split]
  exact ⟨d,halt,out,bound⟩

theorem writer (M : Machine n a) (k : Nat) : LogSpaceMap (ValidTarget.target r M k) := by
  obtain ⟨c,all⟩ := complete r M k
  refine ⟨_,1,machine r M c k,4+8*(3*c+2),fun w => ?_⟩
  obtain ⟨d,h,o,b⟩ := all w
  exact ⟨d,h,Nat.le_trans b (HardFullWriter.space_bound c w),o⟩

end ATL.Complexity.ValidWriter
