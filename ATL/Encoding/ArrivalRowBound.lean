import ATL.Encoding.ArrivalRowAccounting

/-! Sum the actual first halts. A single simulation budget for the
batch is computable without generating a profile or testing a hit. -/
namespace ATL.Encoding.Listed.Forward.RowMachine
open Slices

def budget (N : Nat) := 132*N^3 + 39*N^2 + 17*N

def ticks (w : Word) : Nat :=
  match Slices.parse w with
  | none => 0
  | some y => elapsed (capacity y).val y.keys.val y.rows

theorem bounds (w : Word) : Ticket.ticks w ≤ ticks w ∧ ticks w ≤ budget w.length := by
  have g := (Ticket.bounds w).2
  rw [Ticket.ticks,Slices.parse_eq] at g
  rw [Ticket.ticks,ticks,Slices.parse_eq]
  cases h : decodeGame w with
  | none => exact ⟨Nat.le_refl _,Nat.zero_le _⟩
  | some x =>
    rw [h] at g
    have e := (decodeGame_iff ..).mp h
    have l := aggregate x
    have t := (Tape.valid x).1
    rw [← e] at l t
    have f : (parts x).length ≤ w.length := by simpa [parts] using (GameBounds.decoded h).states
    simp only [Option.map_some,view] at g t ⊢
    rw [split,budget]
    omega

theorem valid (x : GameInput) :
    elapsed (capacity (view x)).val x.states.val (parts x) ≤ budget (encodeGame x).length := by
  have h := (bounds (encodeGame x)).2
  rw [ticks,Slices.parse_eq,decodeGame_encode] at h
  exact h

theorem sharp (n : Nat) :
    let w := encodeGame (Diagonal.game n)
    w.length^3 ≤ 15^3*ticks w :=
  Nat.le_trans (Ticket.sharp n) (Nat.mul_le_mul_left _ (bounds _).1)

end ATL.Encoding.Listed.Forward.RowMachine
