import ATL.Encoding.ListedProjectControlModel

namespace ATL.Encoding.Listed.Wire.Pull.Project.Model
open Forward Stack
variable {k p q : Nat}

open RowMachine (Deck)

def inside (tag : Q → Mode) (s : Deck Word) (x : Local.State Q) : State :=
  (tag x.pc,{s with core := x.data})

def wired (f : Deck Word → Deck Word) (tag : Q → Mode) (s : Deck Word) (x : Local.State Q) : State :=
  (tag x.pc,f {s with core := x.data})

theorem segment (P : Local.Program Q) (embed : Local.State Q → State)
    (link : ∀ x, P.final x.pc = false → step (embed x) = embed (Local.step P x))
    {x y : Local.State Q} {n : Nat}
    (h : Local.run P n x = y ∧ ∀ i, P.final (Local.run P i x).pc = true ↔ n ≤ i) :
    run n (embed x) = embed y := by
  induction n generalizing x with
  | zero => exact congrArg embed h.1
  | succ n ih =>
    have live : P.final x.pc = false := Bool.eq_false_iff.mpr (fun e => by
      have := (h.2 0).mp e; omega)
    rw [run,link x live]
    apply ih
    refine ⟨h.1,fun i => ?_⟩
    exact (h.2 (i+1)).trans Nat.succ_le_succ_iff

theorem gaugeStep (s : Deck Word) (x : Local.State Gauge.PC)
    (h : (Gauge.prog .source).final x.pc = false) :
    step (wired gaugeWire .gauge s x) =
      wired gaugeWire .gauge s (Local.step (Gauge.prog .source) x) := by
  simp only [step,wired,control,invoke,h,Bool.false_eq_true,if_false,Local.step]
  rfl

theorem cutStep (s : Deck Word) (x : Prep.State) (h : Cut.prog.final x.pc = false) :
    step (wired cutWire .cut s x) = wired cutWire .cut s (Local.step Cut.prog x) := by
  simp only [step,wired,control,invoke,h,Bool.false_eq_true,if_false,Local.step]
  rfl

theorem pipeStep (s : Deck Word) (x : Pipe.State) (h : Pipe.prog.final x.pc = false) :
    step (inside .pipe s x) = inside .pipe s (Local.step Pipe.prog x) := by
  simp only [step,inside,control,invoke,h,Bool.false_eq_true,if_false,Local.step]
  rfl

theorem resolveStep (s : Deck Word) (x : Resolve.State) (h : Resolve.prog.final x.pc = false) :
    step (wired resolveWire .resolve s x) = wired resolveWire .resolve s (Local.step Resolve.prog x) := by
  simp only [step,wired,control,invoke,h,Bool.false_eq_true,if_false,Local.step]
  rfl

def work (w o : Word) (k p n d : Nat) : Deck Word :=
  ⟨{uniform [] with width := marks d},marks p,marks k,marks n,w,o⟩

theorem unary_eq (n : Nat) : Stack.unary n = marks n := by
  induction n <;> simp_all [Stack.unary,marks,List.replicate_succ]

end ATL.Encoding.Listed.Wire.Pull.Project.Model
