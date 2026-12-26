import ATL.Satisfiability.TreeOverhead

/-! A conservative logical price. Every trial probe gets enough credit
for any of the three local clocks. Intersections and final lookup use
the separate equality counter. No bit cost is assigned to equality,
profile decoding, construction of the enumerations or memory access. -/
namespace ATL.TreeAutomaton.Eval
open AlternatingTree Data FinalTree Model.Moore
variable {n p : Nat}

def price (m h d : Nat) :=
  m * (d*d + 1) + h * (d*h) * (2*h) + directionCost h d

def fits (x k : Nat) := x ≤ 2^k
namespace fits
variable {x y i j : Nat}

theorem scalar (x : Nat) : fits x x := Nat.le_of_lt Nat.lt_two_pow_self

theorem mul (a : fits x i) (b : fits y j) : fits (x*y) (i+j) := by
  unfold fits
  rw [Nat.pow_add]
  exact Nat.mul_le_mul a b

theorem add (a : fits x i) (b : fits y j) : fits (x+y) (i+j+1) := by
  have t := Nat.le_trans a (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right i j))
  have u := Nat.le_trans b (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left j i))
  unfold fits
  rw [Nat.pow_succ]
  omega

theorem cap (h : Nat) : fits (3^h) (2*h) := by
  unfold fits
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

end fits

def pricePower (m h d : Nat) :=
  (m + (d+d+1+1) + (h + (d+h) + (2+h)) + 1) +
    (2 + (h + (h + (h + (d+h)))) + (2*h + (4 + (h+h))) + 1) + 1

theorem price_bound (m h d : Nat) : fits (price m h d) (pricePower m h d) := by
  have a := fits.scalar m
  have b := fits.scalar h
  have c := fits.scalar d
  have r := a.mul ((c.mul c).add (fits.scalar 1))
  have s := (b.mul (c.mul b)).mul ((fits.scalar 2).mul b)
  have v := ((fits.scalar 2).mul (b.mul (b.mul (b.mul (c.mul b))))).add
    ((fits.cap h).mul ((fits.scalar 4).mul (b.mul b)))
  exact (r.add s).add v

def extraPower (h : Nat) :=
  let t := 2*h + (4 + (h+h))
  2*h + (2*h+1+1 + (2*h + t)) + t + 1

theorem extra_bound (h : Nat) : fits (extraCost h) (extraPower h) := by
  have a := fits.cap h
  have b := fits.scalar h
  have t := a.mul ((fits.scalar 4).mul (b.mul b))
  exact (a.mul ((a.add (fits.scalar 1)).mul (a.mul t))).add t

def charged (f : InputFormula n p) :=
  let m := f.decode.nodeCount
  (timed f).probes * price m (2*m) (directions n m) + (instanceData f).administrative.probes

def chargePower (n m : Nat) :=
  boundPower n m + pricePower m (2*m) (directions n m) + extraPower (2*m) + 1

theorem charged_bound (f : InputFormula n p) :
    charged f ≤ 2 ^ chargePower n f.decode.nodeCount := by
  have u := (instanceData f).administrative_spec
    (represents (uniformMoves_pos n (projected f).decode.nodeCount) (projected f))
  have a := u.2
  rw [states_count] at a
  exact ((fits.mul (timed_bound f) (price_bound _ _ _)).add (Nat.le_trans a (extra_bound _)))

theorem charge_power_le (n m : Nat) :
    chargePower n m ≤ (100 + 10 * scale n) * (m+2)^(n+2) := by
  have b := power_le n m
  have w : m+2 ≤ (m+2)^(n+2) :=
    Nat.le_trans (Nat.le_of_eq (Nat.pow_one (m+2)).symm)
      (Nat.pow_le_pow_right (by omega) (by omega))
  have small : directions n m ≤ scale n * (m+2)^(n+2) :=
    Nat.le_trans (direction_bound n m)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [Nat.add_mul,Nat.mul_assoc] at b
  rw [Nat.add_mul,Nat.mul_assoc]
  dsimp only [chargePower,pricePower,extraPower]
  omega

theorem charged_correct (players : 0 < n) (f : InputFormula n p) :
    ((timed f).out = true ↔ ConcurrentSat players f.decode) ∧
    charged f ≤ 2 ^ ((100 + 10 * scale n) * (f.decode.nodeCount+2)^(n+2)) :=
  ⟨(timed_correct players f).1,Nat.le_trans (charged_bound f)
    (Nat.pow_le_pow_right (by decide) (charge_power_le n _))⟩

end ATL.TreeAutomaton.Eval
