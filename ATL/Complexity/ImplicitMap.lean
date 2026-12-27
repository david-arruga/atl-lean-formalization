import ATL.Complexity.ImplicitPinned

/-! The two-state target has one player per variable of the
counterexample tableau. The coalition contains exactly the first
block, with every other position left to the opponent. -/
namespace ATL.Complexity.Implicit.Projection
open Encoding ATSVerifier ATSClauses
variable {n a : Nat} {V : Language} (M : Machine n a)

def output (H p k : Nat) (w : Word) : Word :=
  Wire.printQuery (first p (count n a H (p+k))) (reject (formula M H (p+k) w))
    (by unfold count; omega)

theorem maps {d : Nat} (dec : M.DecidesWithin V (fun n => (n+2)^d))
    (w : Word) (H p k : Nat) (fit : 2*w.length+1+(p+k) ≤ H) (clock : (2*w.length+1+(p+k)+2)^d ≤ H) :
    (Wire.Pre (output M H p k w) ↔ accepts V w p k) ∧
    (Wire.Holds (output M H p k w) ↔ accepts V w p k) := by
  have t := Wire.reduction (first p (count n a H (p+k))) (reject (formula M H (p+k) w))
    (by unfold count; omega)
  suffices e : Boolean.truth (first p (count n a H (p+k))) (reject (formula M H (p+k) w)) ↔
      accepts V w p k from ⟨t.1.trans e,t.2.trans e⟩
  rw [game _ _ (by unfold count; omega),accepts]
  apply exists_congr
  intro x
  have e := not_congr (iff_counter M dec w fit clock x)
  simpa only [not_exists,not_and] using e

def writer (s j d : Nat) (w : Word) :=
  output M ((w.length+2)^ATSSequential.exponent s j d) ((w.length+2)^s) ((w.length+2)^j) w

theorem correct {d : Nat} (dec : M.DecidesWithin V (fun n => (n+2)^d))
    (s j : Nat) (w : Word) :
    (Wire.Pre (writer M s j d w) ↔ accepts V w ((w.length+2)^s) ((w.length+2)^j)) ∧
    (Wire.Holds (writer M s j d w) ↔ accepts V w ((w.length+2)^s) ((w.length+2)^j)) := by
  obtain ⟨l,r⟩ := ATSSequential.horizon s j d w.length
  exact maps M dec w _ _ _ (by omega) (Nat.le_trans (Nat.pow_le_pow_left (by omega) d) r)

end ATL.Complexity.Implicit.Projection
