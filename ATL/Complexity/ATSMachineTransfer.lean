import ATL.Complexity.HardWriter
import ATL.Complexity.ATSDialogueTransfer
import ATL.Complexity.ATSVerifierFamilyBounded

/-! MC-011. Conditional many-one reductions in the project's
transducer model. Each hypothesis asks for a first halt and exact
output on every word at the horizon selected by the corresponding
verifier theorem. An indexed charge alone does not supply this
machine. The separate source conditions remain explicit. -/
namespace ATL.Complexity.ATSMachineTransfer
open Encoding HardWriter ATSOnWords ATSVerifier.Family

/-- Only the sequential compiler's chosen horizon is required. -/
def SequentialWriter : Prop :=
  ∀ {n a : Nat} (M : Machine n a) (s k d : Nat),
    Timed (fun w => (ATSSequential.write M s k (ATSSequential.exponent s k d) w).out)

/-- The bounded-length compiler uses its own, smaller horizon. -/
def BoundedWriter : Prop :=
  ∀ {n a : Nat} (M : Machine n a) (k d : Nat),
    Timed (fun w => (Bounded.write M k (exponent k d) w).out)

variable {L : Language}

theorem sequential_map (source : ATSSequential.Verifiable L) (writer : SequentialWriter) :
    ∃ f : Word → Word, Timed f ∧ ∀ w,
      ATSSNSAT.Input.Legal (f w) ∧ (Holds (f w) ↔ L w) := by
  obtain ⟨V,s,k,⟨d,n,a,M,dec⟩,ok⟩ := source
  refine ⟨_,writer M s k d,fun w => ?_⟩
  obtain ⟨legal,h,_⟩ := ATSSequential.project M dec s k w
  exact ⟨legal,h.trans (ok w).symm⟩

theorem sequential (source : ATSSequential.Verifiable L) (writer : SequentialWriter) :
    Reduces L Holds := by
  obtain ⟨f,t,h⟩ := sequential_map source writer
  exact ⟨f,t,fun w => (h w).2⟩

theorem dialogue {S : Type} (C : ATSDialogue.Controller S) (O : Word → Bool)
    {V : Language} {s k : Nat} (d : ATSDialogue.Decides C O L s)
    (c : ATSDialogue.Checks C O V s k) (v : InP V) (writer : SequentialWriter) :
    Reduces L Holds :=
  sequential (ATSDialogue.verified C O d c v) writer

/-- One transducer supplies both equivalences. Its output always
decodes to a valid listed system with a single next applied to
an atom, including when the input has no accepting certificate. -/
theorem bounded_map (source : Bounded.Verifiable L) (writer : BoundedWriter) :
    ∃ f : Word → Word, Timed f ∧ ∀ w,
      Promised (f w) ∧ (Pre (f w) ↔ L w) ∧ (Holds (f w) ↔ L w) := by
  obtain ⟨V,k,⟨d,n,a,M,dec⟩,ok⟩ := source
  refine ⟨_,writer M k d,fun w => ?_⟩
  obtain ⟨valid,p,h,_⟩ := Bounded.project dec k w
  exact ⟨valid,p.trans (ok w).symm,h.trans (ok w).symm⟩

theorem bounded (source : Bounded.Verifiable L) (writer : BoundedWriter) :
    Reduces L Pre := by
  obtain ⟨f,t,h⟩ := bounded_map source writer
  exact ⟨f,t,fun w => (h w).2.1⟩

theorem one_step (source : Bounded.Verifiable L) (writer : BoundedWriter) :
    Reduces L Holds := by
  obtain ⟨f,t,h⟩ := bounded_map source writer
  exact ⟨f,t,fun w => (h w).2.2⟩

end ATL.Complexity.ATSMachineTransfer
