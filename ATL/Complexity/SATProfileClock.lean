import ATL.Complexity.SATProfileNext

/-! Charge field construction, the entire profile loop and erasure.
The per-profile visitor budget remains explicit. -/
namespace ATL.Complexity.SATProfileClock
open Encoding SATProfileBuild SATProfileLoop TypeElimination.Voting

theorem build (n w b : Nat) (hn : n ≤ b) (hw : w ≤ 2*b) (hc : cells n w ≤ 2*b) :
    cost n w ≤ 100*(b+5)^3 := by
  have p : 2*w+9+SATProfileField.price (cells n w) w ≤ 12*(b+5) := by
    unfold SATProfileField.price; omega
  have t := Nat.mul_le_mul (by omega : w+1 ≤ 2*(b+5)) p
  rw [Nat.mul_mul_mul_comm,← Nat.pow_two] at t
  have a : SATProfileField.cost (cells n w) w ≤ 30*(b+5)^2 := by
    have := SATRegisterClock.grow b 2 (by decide)
    unfold SATProfileField.cost SATProfileRepeat.clock; omega
  have h : 2*n+9+SATProfileField.cost (cells n w) w ≤ 32*(b+5)^2 := by
    have := SATRegisterClock.grow b 2 (by decide)
    omega
  have z := Nat.mul_le_mul (by omega : n+1 ≤ b+5) h
  rw [Nat.mul_left_comm,← Nat.pow_succ'] at z
  change _ ≤ 32*(b+5)^3 at z
  have := SATRegisterClock.grow b 3 (by decide)
  unfold cost SATProfileRepeat.clock; omega

variable {u : Word} {x : FormulaInput}
local notation "B" => u.length
local notation "n" => x.players
local notation "m" => List.length (slots x.tree)
local notation "w" => (m+m)

theorem space (h : SATInput.parse u = some x) : cells n w ≤ 2*B := by
  have := SATInput.size h
  unfold cells
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add]
  omega

theorem total (h : SATInput.parse u = some x) (c : Nat) :
    clock w n c ≤ 110*(B+5)^3 + 2^(2*B)*(c+4*B+7) := by
  have cap := SATRegisterAddress.capacity x
  have eq := ((SATInput.parse_iff ..).mp h).1
  have sz := SATInput.size h
  have sc := space h
  have a := build n w B (by omega) (by rw [eq]; omega) sc
  unfold cells at sc
  have p : price w n c ≤ c+4*B+7 := by unfold price; omega
  have z := Nat.mul_le_mul (SATVoteDigits.bound h) p
  have := SATRegisterClock.grow B 3 (by decide)
  unfold clock; omega

end ATL.Complexity.SATProfileClock
