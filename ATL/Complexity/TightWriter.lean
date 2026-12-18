import ATL.Complexity.TightTarget

/-! Emit the support clause from a saved register bank, then resume
the original one-player reduction at the deadline. -/
namespace ATL.Complexity.TightWriter
open Encoding Transducer HardAtomPrint HardLiveAtom HardDeadlineWord HardRowBank
open Adjacent RegisterAccess OutputLoop HardDouble HardAtomSpace
open HardCompose HardStatic
variable {n a : Nat}

def clause (n a k : Nat) :=
  let mark := before [false,true,true,true] (tagCode n a k .center)
  before HardDeadline.orBits (inv (alt mark (inv mark)))

theorem emit {c k : Nat} {w : Word} {t : BinaryCounter.Tape} (s : Bank c k w t 0)
    (room : Room n a k c w) :
    Call (0 : Position w) (offset c 5 w) (clause n a k) t t true
      (TightPad.bits ((HardNames.names n a (span k w.length)).tag .center)) := by
  have mark := seq_run (literal_run 0 _ _ [false,true,true,true]) (tag_ok s room 0 .center)
  exact seq_run (literal_run 0 _ _ HardDeadline.orBits)
    (seq_run (literal_run 0 _ _ HardDeadline.negBits)
      (seq_run (literal_run 0 _ _ HardDeadline.orBits)
        (seq_run mark (seq_run (literal_run 0 _ _ HardDeadline.negBits) mark))))

def start (n a c k : Nat) :=
  (FixedStart.machine 1 n a c k).chain
    (HardAtomPrint.seq (clause n a k) (HardDeadlineMachine.program n a k)).runOn

def machine (M : Machine n a) (c k : Nat) :=
  let guard := (start n a c k).chain (FixedRows.program 1 M k).runOn
  let rows := (HardRowStart.grow guard).chain (HardSeedMachine.program M k).runOn
  rows.chain (FixedWriter.program 1 M k).runOn

theorem prepared (n a k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let T := start n a c k
      Room n a k c w ∧
      ∃ d, T.FirstHalt w d ∧ T.output w d = TightTarget.first n a k w ∧
        (T.run w d).input = 0 ∧ (T.run w d).head = offset c 5 w ∧
        Bank c k w (T.run w d).tape 0 ∧ T.space w d ≤ offset c 6 w := by
  obtain ⟨c,all⟩ := FixedStart.prepared 1 n a k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨room,b,h,o,i,p,s,l⟩ := all w
  have run := seq_run (literal_run 0 _ _ lead) (seq_run (HardDeadline.run room 0 s)
    (literal_run 0 _ _ HardDeadline.negBits))
  rw [← List.append_assoc] at run
  exact ⟨room,HardDeadlineMachine.append h o i p s l
    (seq_run (emit s room) run)⟩

theorem complete (M : Machine n a) (k : Nat) :
    ∃ c : Nat, ∀ w : Word,
      let T := machine M c k
      ∃ d, T.FirstHalt w d ∧ T.output w d = TightTarget.target M k w ∧
        T.space w d ≤ offset c 8 w := by
  obtain ⟨c,all⟩ := prepared n a k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨room,b,h,o,i,p,s,l⟩ := all w
  obtain ⟨_,h₁,o₁,i₁,p₁,s₁,l₁⟩ :=
    HardDeadlineMachine.append h o i p s l (FixedRows.run 1 M room 0 s)
  obtain ⟨_,h₂,o₂,i₂,p₂,s₂,l₂⟩ := HardRowStart.allocate h₁ o₁ i₁ p₁ s₁ l₁
  obtain ⟨_,h₃,o₃,i₃,p₃,s₃,l₃⟩ := HardSeedMachine.append h₂ o₂ i₂ p₂ s₂ l₂
    (seq_run (HardSeedPrint.run room s₂ M) (literal_run 0 _ _ HardDeadline.negBits))
  obtain ⟨d,halt,out,_,_,_,bound⟩ :=
    HardSeedMachine.append h₃ o₃ i₃ p₃ s₃ l₃ (FixedWriter.suffix 1 room s₃ M)
  rw [TightTarget.split]
  exact ⟨d,halt,out,bound⟩

theorem writer (M : Machine n a) (k : Nat) : LogSpaceMap (TightTarget.target M k) := by
  obtain ⟨c,all⟩ := complete M k
  refine ⟨_,1,machine M c k,4+8*(3*c+2),fun w => ?_⟩
  obtain ⟨d,h,o,b⟩ := all w
  exact ⟨d,h,Nat.le_trans b (HardFullWriter.space_bound c w),o⟩

end ATL.Complexity.TightWriter
