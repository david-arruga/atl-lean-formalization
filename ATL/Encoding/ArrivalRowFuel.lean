import ATL.Encoding.ArrivalRowBound

/-! The driver never evaluates the cost formula. It runs the finite
control and passes the unused part of one common budget to the next row. -/
namespace ATL.Encoding.Listed.Forward.RowMachine
open Slices

def execute : Nat → State → State × Nat
  | 0,x => (x,0)
  | n+1,x => if x.pc == .done then (x,n+1) else execute n (step x)

theorem remaining (n t : Nat) (x : State) (le : t ≤ n)
    (first : ∀ i, (run i x).pc = .done ↔ t ≤ i) :
    execute n x = (run t x,n-t) := by
  induction n generalizing t x with
  | zero =>
    have : t = 0 := by omega
    subst t
    rfl
  | succ n ih =>
    rw [execute]
    cases t with
    | zero =>
      have g : x.pc = .done := (first 0).mpr (Nat.le_refl _)
      rw [if_pos (by simp [g])]
      rfl
    | succ t =>
      have h : x.pc ≠ .done := fun e => Nat.not_succ_le_zero _ ((first 0).mp e)
      rw [if_neg (by simp [h]),run,Nat.succ_sub_succ_eq_sub]
      exact ih t _ (by omega) fun i => (first (i+1)).trans Nat.succ_le_succ_iff

variable {k p : Nat}

def drive : Nat → List (Part k p) → Word → Word → Word → Option (Word × Word × Nat)
  | n,[],c,_,o => some (o,c,n)
  | n,r::rs,c,w,o =>
    let z := execute n (boot r.labels.toList (MenuControl.input r.menus) c w o)
    if z.1.pc == .done then
      drive z.2 rs z.1.data.address z.1.data.field z.1.data.result
    else none

theorem call (n u b : Nat) (r : Part k p) (c o : Word) (h : b+entries r.menus ≤ u)
    (rep : Ticket.Represents u b c) (le : time u b r ≤ n) :
    execute n (start u r c o) =
      (done (Ticket.finish (ActionBits.store r.menus) c) (Stack.unary (indexWidth u))
        (result u b r o),n-time u b r) := by
  rw [remaining n _ _ le (first _ _ _ _ _ h rep),complete _ _ _ _ _ h rep]

end ATL.Encoding.Listed.Forward.RowMachine
