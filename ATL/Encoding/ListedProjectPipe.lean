import ATL.Encoding.ListedProjectRestore

namespace ATL.Encoding.Listed.Wire.Pull.Project.Pipe
open Forward Header
variable {k p q : Nat}

/-! During generation, the two live payload stacks and the width must
survive. Layer does not inspect bits, dst or width. Route its temporary
menu and output there without moving any head. -/
inductive Mode where
  | prepare (s : Prep.Mode)
  | generate (s : Layer.PC)
  | project (s : Batch.Mode)
  | done
  deriving Repr, DecidableEq

def plug (s : Stack.Bank α) (w o d : α) : Stack.Bank α :=
  {s with menu := w,out := o,width := d,dst := s.menu,bits := s.out}

def unplug (s : Stack.Bank α) : Stack.Bank α :=
  {s with menu := s.dst,out := s.bits}

theorem ignores (p : Layer.PC) (s : Stack.Bank Cell) (w o d : Cell) :
    Layer.rule p (unplug (plug s w o d)) = Layer.rule p s := by cases p <;> rfl

def advance : Mode → Stack.Bank Cell → Mode × Stack.Bank Stack.Op
  | .prepare p,h =>
    if Prep.prog.final p then (.generate .flip,Stack.idle) else
      let x := Prep.prog.rule p h
      (.prepare x.1,x.2)
  | .generate p,h =>
    if Layer.prog.final p then (.project .start,Stack.idle) else
      let x := Layer.rule p (unplug h)
      (.generate x.1,plug x.2 .keep .keep .keep)
  | .project p,h =>
    if Batch.prog.final p then (.done,Stack.idle) else
      let x := Batch.prog.rule p h
      (.project x.1,x.2)
  | .done,_ => (.done,Stack.idle)

def prog : Local.Program Mode := ⟨advance,fun p => p == .done⟩
abbrev State := Local.State Mode
def prep (s : Prep.State) : State := ⟨.prepare s.pc,s.data⟩
def gen (w o d : Word) (s : Layer.State) : State := ⟨.generate s.pc,plug s.data w o d⟩
def batch (s : Batch.State) : State := ⟨.project s.pc,s.data⟩

theorem prepStep (x : Prep.State) (h : Prep.prog.final x.pc = false) :
    Local.step prog (prep x) = prep (Local.step Prep.prog x) := by
  simp only [Local.step,prep,prog,advance,h,Bool.false_eq_true,if_false]
  rfl

theorem genStep (w o d : Word) (x : Layer.State) (h : Layer.prog.final x.pc = false) :
    Local.step prog (gen w o d x) = gen w o d (Local.step Layer.prog x) := by
  have e : Stack.top (plug x.data w o d) =
      plug (Stack.top x.data) w.head? o.head? d.head? := rfl
  simp only [Local.step,gen,prog,advance,h,Bool.false_eq_true,if_false,e,ignores]
  rfl

theorem batchStep (x : Batch.State) (h : Batch.prog.final x.pc = false) :
    Local.step prog (batch x) = batch (Local.step Batch.prog x) := by
  simp only [Local.step,batch,prog,advance,h,Bool.false_eq_true,if_false]
  rfl

end ATL.Encoding.Listed.Wire.Pull.Project.Pipe
