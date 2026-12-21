import ATL.Encoding.ArrivalRowControl

/-! Simulate a subroutine exactly up to its first completion. A
subsequent tick will start the next routine without moving any bit. -/
namespace ATL.Encoding.Listed.Forward.RowMachine
open Stack

theorem dispatch {α : Type} (embed : α → State) (trace : Nat → α)
    (n : Nat) (link : ∀ i, i < n → step (embed (trace i)) = embed (trace (i+1))) :
    run n (embed (trace 0)) = embed (trace n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [add,ih (fun i h => link i (by omega))]
    exact link n (by omega)

theorem local_call {Q : Type} (P : Local.Program Q) (embed : Local.State Q → State)
    (link : ∀ x, P.final x.pc = false → step (embed x) = embed (Local.step P x))
    (x : Local.State Q) (n : Nat)
    (first : ∀ i, P.final (Local.run P i x).pc = true ↔ n ≤ i) :
    run n (embed x) = embed (Local.run P n x) := by
  apply dispatch embed (fun i => Local.run P i x)
  intro i lt
  have g : P.final (Local.run P i x).pc = false :=
    Bool.eq_false_iff.mpr (fun e => Nat.not_le_of_lt lt ((first i).mp e))
  rw [link _ g,Local.add]
  rfl

def gen (c s w o : Word) (x : Local.State Layer.PC) : State :=
  ⟨.generate x.pc,⟨x.data,[],c,s,w,o⟩⟩

def tag (s w o : Word) (x : Local.State Ticket.PC) : State :=
  ⟨.tag x.pc,tagWire ⟨x.data,[],[],s,w,o⟩⟩

def emit (c : Word) (x : Config) : State :=
  ⟨.emit x.cpu,menuWire ⟨x.store,[],c,[],[],[]⟩⟩

theorem gen_step (c s w o : Word) (x : Local.State Layer.PC)
    (h : Layer.prog.final x.pc = false) :
    step (gen c s w o x) = gen c s w o (Local.step Layer.prog x) := by
  simp only [step,gen,rule,Local.step,h,Bool.false_eq_true,if_false]
  rfl

theorem tag_step (s w o : Word) (x : Local.State Ticket.PC)
    (h : Ticket.prog.final x.pc = false) :
    step (tag s w o x) = tag s w o (Local.step Ticket.prog x) := by
  simp only [step,tag,rule,Local.step,h,Bool.false_eq_true,if_false]
  rfl

theorem emit_step (c : Word) (x : Config) (h : x.cpu.mode ≠ .done) :
    step (emit c x) = emit c (tick Stack.rule x) := by
  simp only [step,emit,rule,beq_iff_eq,h,if_false]
  rfl

end ATL.Encoding.Listed.Forward.RowMachine
