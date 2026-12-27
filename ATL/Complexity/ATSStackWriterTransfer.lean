import ATL.Complexity.ATSStackWriterTrack
import ATL.Complexity.ATSMachineTransfer

/-! Sufficient stack-program obligations for the two MC-011 reductions.
These statements supply the physical transducer and its clock. A program
for each prescribed word map remains an explicit premise. -/
namespace ATL.Complexity.ATSStack
open Encoding

theorem Program.timed {Q K A : Type} [Listing Q] [Listing K] [Listing A]
    (P : Program Q K A) (k : K) (bit : A → Bool) {f : Word → Word} (d : Nat)
    (h : P.PrintsWithin k bit f (fun n => (n+2)^d)) : HardWriter.Timed f := by
  refine ⟨_,_,P.printer k bit,12+(d+(d+1)),fun w => ?_⟩
  obtain ⟨t,le,halt,out⟩ := P.printWithin k bit h w
  exact ⟨t,Nat.le_trans le (Nat.le_trans (Program.printClock_poly _ d)
    (absorb_coefficient _ _ _)),halt,out⟩

/-- All the listed types, the chosen track and the bit projection are
fixed before the input is supplied. -/
def Printable (f : Word → Word) : Prop :=
  ∃ (Q K A : Type) (_ : Listing Q) (_ : Listing K) (_ : Listing A)
    (P : Program Q K A) (k : K) (bit : A → Bool) (d : Nat),
    P.PrintsWithin k bit f (fun n => (n+2)^d)

theorem Printable.timed {f : Word → Word} (h : Printable f) : HardWriter.Timed f := by
  obtain ⟨Q,K,A,lq,lk,la,P,k,bit,d,e⟩ := h
  exact P.timed k bit d e

theorem sequentialWriter
    (h : ∀ {n a : Nat} (M : Machine n a) (s k d : Nat),
      Printable (fun w => (ATSSequential.write M s k (ATSSequential.exponent s k d) w).out)) :
    ATSMachineTransfer.SequentialWriter :=
  fun M s k d => (h M s k d).timed

open ATSVerifier.Family

theorem boundedWriter
    (h : ∀ {n a : Nat} (M : Machine n a) (k d : Nat),
      Printable (fun w => (Bounded.write M k (exponent k d) w).out)) :
    ATSMachineTransfer.BoundedWriter :=
  fun M k d => (h M k d).timed

end ATL.Complexity.ATSStack
