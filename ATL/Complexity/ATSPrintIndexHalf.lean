import ATL.Complexity.ATSPrintIndexCopy

/-! Division by two and the low output digit. Each pair of unary
markers leaves one marker on the corresponding quotient stack.
A final unpaired value marker gives the next digit. -/
namespace ATL.Complexity.ATSPrintIndex
open Encoding ATSStack

def low (x : Nat) := decide (x%2 = 1)

theorem low_two (x : Nat) : low (x+2) = low x := by
  unfold low
  rw [show (x+2)%2 = x%2 by omega]

theorem decompose (x : Nat) : 2*(x/2)+(low x).toNat = x := by
  by_cases odd : x%2 = 1 <;> simp [low,odd] <;> omega

theorem half_limit (n i x y u : Nat) (tail : Word) :
    Route (cfg (.halfLimit false) (unary n) (unary i) x y u 0 tail) (x+1)
      (cfg (.halfValue false) (unary n) (unary i) 0 y (u+x/2) 0 tail) := by
  match x with
  | 0 => exact single rfl (by intro j; cases j <;> rfl)
  | 1 =>
    have p : Route (cfg (.halfLimit false) (unary n) (unary i) 1 y u 0 tail) 1
        (cfg (.halfLimit true) (unary n) (unary i) 0 y u 0 tail) :=
      single rfl (by intro j; cases j <;> rfl)
    exact p.trans (single rfl (by intro j; cases j <;> rfl))
  | x+2 =>
    have p : Route (cfg (.halfLimit false) (unary n) (unary i) (x+2) y u 0 tail) 1
        (cfg (.halfLimit true) (unary n) (unary i) (x+1) y u 0 tail) :=
      single rfl (by intro j; cases j <;> rfl)
    have r : Route (cfg (.halfLimit true) (unary n) (unary i) (x+1) y u 0 tail) 1
        (cfg (.halfLimit false) (unary n) (unary i) x y (u+1) 0 tail) :=
      single rfl (by intro j; cases j <;> rfl)
    rw [show u+(x+2)/2 = (u+1)+x/2 by omega]
    exact ((p.trans r).trans (half_limit n i x y (u+1) tail)).mono (by omega)

def finish (u : Nat) := if u = 0 then Q.done true else .copy false

theorem half_value (n i y u v : Nat) (tail : Word) :
    Route (cfg (.halfValue false) (unary n) (unary i) 0 y u v tail) (y+1)
      (cfg (finish u) (unary n) (unary i) 0 0 u (v+y/2) (low y :: tail)) := by
  match y with
  | 0 => cases u <;> exact single rfl (by intro j; cases j <;> rfl)
  | 1 =>
    have p : Route (cfg (.halfValue false) (unary n) (unary i) 0 1 u v tail) 1
        (cfg (.halfValue true) (unary n) (unary i) 0 0 u v tail) :=
      single rfl (by intro j; cases j <;> rfl)
    cases u <;> exact p.trans (single rfl (by intro j; cases j <;> rfl))
  | y+2 =>
    have p : Route (cfg (.halfValue false) (unary n) (unary i) 0 (y+2) u v tail) 1
        (cfg (.halfValue true) (unary n) (unary i) 0 (y+1) u v tail) :=
      single rfl (by intro j; cases j <;> rfl)
    have r : Route (cfg (.halfValue true) (unary n) (unary i) 0 (y+1) u v tail) 1
        (cfg (.halfValue false) (unary n) (unary i) 0 y u (v+1) tail) :=
      single rfl (by intro j; cases j <;> rfl)
    rw [show v+(y+2)/2 = (v+1)+y/2 by omega,low_two]
    exact ((p.trans r).trans (half_value n i y u (v+1) tail)).mono (by omega)

theorem divide (n i x y : Nat) (tail : Word) :
    Route (cfg (.halfLimit false) (unary n) (unary i) x y 0 0 tail) (x+y+2)
      (cfg (finish (x/2)) (unary n) (unary i) 0 0 (x/2) (y/2) (low y :: tail)) := by
  have p := half_limit n i x y 0 tail
  have r := half_value n i y (x/2) 0 tail
  simp only [Nat.zero_add] at p r
  exact (p.trans r).mono (by omega)

end ATL.Complexity.ATSPrintIndex
