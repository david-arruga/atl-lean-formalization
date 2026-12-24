import ATL.Encoding.ArrivalCommonRadixCompiler

namespace ATL.Encoding.Listed.Forward.Common.Restricted.Compiler
open Stack

def parse (x : Local.State Pilot.PC) : State := ⟨.parse x.pc,Engine.pilot x.data []⟩
def collect (l o : Word) (q d : Nat) (x : Local.State Census.PC) : State :=
  ⟨.collect x.pc,Engine.prime x.data l o (unary q) (unary d) []⟩
def width (l o : Word) (q d : Nat) (x : Local.State Gauge.PC) : State :=
  ⟨.width x.pc,Engine.prime (Prime.upper x.data) l o (unary q) (unary d) []⟩
def identity (i t : Word) (q k p d : Nat) (x : Local.State Preamble.PC) : State :=
  ⟨.identity x.pc,front x.data i (unary q) (unary k) (unary p) (unary d) t []⟩
def dictionary (o t : Word) (x : Local.State Join.PC) : State :=
  ⟨.dictionary x.pc,back x.data o t []⟩

theorem parseStep (x : Local.State Pilot.PC)
    (h : Pilot.prog.final x.pc = false) :
    step (parse x) = parse (Local.step Pilot.prog x) := by
  simp only [step,parse,rule,Local.step,h,Bool.false_eq_true,if_false]
  rfl

theorem collectStep (l o : Word) (q d : Nat) (x : Local.State Census.PC)
    (h : Capture.prog.final x.pc = false) :
    step (collect l o q d x) = collect l o q d (Local.step Capture.prog x) := by
  simp only [step,collect,rule,Local.step,h,Bool.false_eq_true,if_false]
  rfl

theorem widthStep (l o : Word) (q d : Nat) (x : Local.State Gauge.PC)
    (h : (Gauge.prog .source).final x.pc = false) :
    step (width l o q d x) = width l o q d (Local.step (Gauge.prog .source) x) := by
  simp only [step,width,rule,Local.step,h,Bool.false_eq_true,if_false]
  rfl

theorem identityStep (i t : Word) (q k p d : Nat) (x : Local.State Preamble.PC)
    (h : Preamble.prog.final x.pc = false) :
    step (identity i t q k p d x) = identity i t q k p d (Local.step Preamble.prog x) := by
  simp only [step,identity,rule,Local.step,h,Bool.false_eq_true,if_false]
  rfl

theorem dictionaryStep (o t : Word) (x : Local.State Join.PC)
    (h : Join.prog.final x.pc = false) :
    step (dictionary o t x) = dictionary o t (Local.step Join.prog x) := by
  simp only [step,dictionary,rule,Local.step,h,Bool.false_eq_true,if_false]
  rfl

end ATL.Encoding.Listed.Forward.Common.Restricted.Compiler
