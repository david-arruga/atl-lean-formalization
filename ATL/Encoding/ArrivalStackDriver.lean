import ATL.Encoding.ArrivalStackRow

/-! Run the binary stacks to completion within the input-derived bound.
Agreement here does not require the menus and cache to be well formed. -/
namespace ATL.Encoding.Listed.Forward.Stack

def execute : Nat → Config → Config
  | 0,m => m
  | n+1,m => if m.cpu.mode == .done then m else execute n (tick rule m)

theorem stop (m : Config) (h : m.cpu.mode = .done) : tick rule m = m := by
  obtain ⟨⟨mode,flag⟩,s⟩ := m
  change mode = .done at h
  subst mode
  rfl

theorem agrees (n : Nat) (m : Config) : execute n m = run rule n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [execute,run]
    split
    · rename_i h
      rw [stop _ (eq_of_beq h),← ih]
      cases n with
      | zero => rfl
      | succ n => rw [execute,if_pos h]
    · exact ih _

def outcome (m : Config) := if m.cpu.mode == .done then some m.store.out else none

def result : MenuControl.State → Option Word
  | .done _ _ _ o => some o
  | _ => none

theorem outcome_eq (x : MenuControl.State) (m : Config) (h : sim x m) :
    outcome m = result x := by
  cases e : MenuControl.stopped x with
  | false =>
    have ne : m.cpu.mode ≠ .done := by rw [Ne,observation x _ h,e]; decide
    rw [outcome,if_neg (fun g => ne (eq_of_beq g))]
    cases x <;> first | rfl | contradiction
  | true =>
    cases x <;> try contradiction
    obtain ⟨n,rfl⟩ := h
    rfl

def call (s c : Word) (w : Nat) (o : Word) :=
  outcome (execute (MenuControl.fuel s c) (boot s c w o))

theorem call_eq (s c : Word) (w : Nat) (o : Word) :
    call s c w o = result (MenuControl.execute (MenuControl.fuel s c)
      (.readMenu s c w 0 0 o)) := by
  rw [call,agrees,MenuControl.agrees]
  exact outcome_eq _ _ (runs (.readMenu s c w 0 0 o) (boot s c w o) rfl _)

end ATL.Encoding.Listed.Forward.Stack
