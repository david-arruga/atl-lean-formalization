import ATL.Encoding.ArrivalRowPhysical

/-! No odd tick can finish an active row. Include cleanup before
observing the final address and the running output. -/
namespace ATL.Encoding.Listed.Forward.RowMachine

def after : Nat → System → System
  | 0,m => m
  | n+1,m => after n (pulse m)

theorem even (m : State) (n : Nat) :
    after (2*n) (install m) = install (run n m) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,after,after,double,ih,run]

theorem successor (m : System) (n : Nat) : after (n+1) m = pulse (after n m) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => exact ih _

theorem odd (m : State) :
    halted (pulse (install m)).phase = halted (install m).phase := by
  simp only [pulse,install]
  split
  · rfl
  · rename_i h
    exact (Bool.eq_false_iff.mpr h).symm

theorem observation (m : State) (n : Nat) :
    halted (after n (install m)).phase = true ↔ (run (n/2) m).pc = .done := by
  generalize e : n/2 = j
  have h : n = 2*j ∨ n = 2*j+1 := by omega
  rcases h with rfl|rfl
  · rw [even]; simp [halted,install]
  · rw [successor,even,odd]; simp [halted,install]

theorem physical (u b : Nat) (r : Slices.Part k p) (c o : Word) (h : b+entries r.menus ≤ u)
    (rep : Ticket.Represents u b c) :
    let m := install (start u r c o)
    let t := 2*time u b r
    after t m = install (done (Ticket.finish (ActionBits.store r.menus) c)
        (Stack.unary (indexWidth u)) (result u b r o)) ∧
    ∀ n, halted (after n m).phase = true ↔ t ≤ n := by
  dsimp only
  constructor
  · rw [even,complete _ _ _ _ _ h rep]
  · intro n
    rw [observation,first _ _ _ _ _ h rep]
    omega

end ATL.Encoding.Listed.Forward.RowMachine
