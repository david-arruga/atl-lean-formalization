import ATL.Encoding.ArrivalEngineControl

/-! Simulation up to each return. The saved start and identity counter
survive the count. The address and input survive prefix emission. -/
namespace ATL.Encoding.Listed.Forward.Engine
open Stack

def header (x : Local.State Pilot.PC) : State :=
  ⟨.pilot x.pc,pilot x.data []⟩

def count (l o : Word) (q d : Nat) (x : Local.State Prime.PC) : State :=
  ⟨.prime x.pc,prime x.data l o (unary q) (unary d) []⟩

def emit (i a : Word) (q k p d : Nat) (x : Local.State Preamble.PC) : State :=
  ⟨.preamble x.pc,preamble x.data i (unary q) (unary k) (unary p) (unary d) a []⟩

def directory (x : Feed.State) : State := ⟨.feed x.pc,⟨x.aux,x.data⟩⟩

theorem header_step (x : Local.State Pilot.PC) (h : Pilot.prog.final x.pc = false) :
    step (header x) = header (Local.step Pilot.prog x) := by
  simp only [step,header,rule,Local.step,h,Bool.false_eq_true,if_false]
  rfl

theorem count_step (l o : Word) (q d : Nat) (x : Local.State Prime.PC)
    (h : Prime.prog.final x.pc = false) :
    step (count l o q d x) = count l o q d (Local.step Prime.prog x) := by
  simp only [step,count,rule,Local.step,h,Bool.false_eq_true,if_false]
  rfl

theorem emit_step (i a : Word) (q k p d : Nat) (x : Local.State Preamble.PC)
    (h : Preamble.prog.final x.pc = false) :
    step (emit i a q k p d x) = emit i a q k p d (Local.step Preamble.prog x) := by
  simp only [step,emit,rule,Local.step,h,Bool.false_eq_true,if_false]
  rfl

theorem directory_step (x : Feed.State) (h : x.pc ≠ .done) :
    step (directory x) = directory (Feed.step x) := by
  simp only [step,directory,rule,beq_iff_eq,h,if_false]
  rfl

end ATL.Encoding.Listed.Forward.Engine
