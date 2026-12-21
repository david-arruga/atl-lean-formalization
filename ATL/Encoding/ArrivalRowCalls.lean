import ATL.Encoding.ArrivalRowSetup

/-! Exact control transfers from generation to tagging to menu scans.
The tagged cache stays on the same physical stack throughout. -/
namespace ATL.Encoding.Listed.Forward.RowMachine
open Stack Slices Wire.Pull.Header
variable {k p : Nat}

theorem generate (d : Menus k) (c s w o : Word) :
    run (Layer.time d + 1) (gen c s w o (Layer.boot (MenuControl.input d))) =
      tag s w o (Ticket.boot (Layer.stream (ActionBits.store d)) c) := by
  rw [add,local_call _ _ (gen_step c s w o) _ _ (Layer.first d),Layer.generated]
  rfl

theorem frame (u b : Nat) (ps : List Word) (c s o : Word) (w : Nat)
    (h : b+ps.length ≤ u) (rep : Ticket.Represents u b c) :
    run (Ticket.time u b ps + 1)
      (tag s (unary w) o (Ticket.boot (Layer.stream ps) c)) =
      emit (Ticket.finish ps c) (Stack.boot s (Ticket.cache u b ps) w o) := by
  rw [add,local_call _ _ (tag_step s _ o) _ _ (Ticket.first h rep),Ticket.ready h rep]
  rfl

theorem last (x : Config) (n : Nat) :
    Stack.run Stack.rule (n+1) x = tick Stack.rule (Stack.run Stack.rule n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih _

def cleanup (cache c w a o : Word) : State :=
  ⟨.erase,⟨{ uniform [] with right := cache, player := a },[],c,[],w,o⟩⟩

theorem scan (u b : Nat) (r : Part k p) (c o : Word) (h : b+entries r.menus ≤ u) :
    let cache := Tape.stream (MenuControl.items u b r)
    let x := Stack.boot (MenuControl.input r.menus) cache (indexWidth u)
      (MenuControl.push r.labels.toList o)
    run (MenuControl.duration u b r + 1) (emit c x) =
      cleanup cache c (unary (indexWidth u)) (unary k)
        (MenuControl.push (Tape.render u (build b) r).block.out.bits o) := by
  intro cache x
  obtain ⟨e,f⟩ := Stack.exact_row u b r o h
  have g : run (MenuControl.duration u b r) (emit c x) =
      emit c (Stack.run Stack.rule (MenuControl.duration u b r) x) := by
    apply dispatch (emit c) (fun i => Stack.run Stack.rule i x)
    intro i lt
    rw [last,emit_step _ _ (fun z => Nat.not_le_of_lt lt ((f i).mp z))]
  rw [add,g]
  unfold x cache
  rw [e]
  rfl

end ATL.Encoding.Listed.Forward.RowMachine
