import ATL.Model.FixedCoalitionTest

/-! Independent finite regression for EQ-007. Each four-bit vector is a
valuation of the four distinct leaves, in row-major order. -/
namespace ATL.Checks.CoalitionMatrices
open FixedCoalitionTest

abbrev Matrix := Bool × Bool × Bool × Bool

def entry (m : Matrix) (i j : Bool) : Bool :=
  if i then (if j then m.2.2.2 else m.2.2.1) else (if j then m.2.1 else m.1)

def bits := [false, true]

def matrices : List Matrix :=
  bits.flatMap fun a => bits.flatMap fun b => bits.flatMap fun c =>
    bits.map fun d => (a, b, c, d)

theorem enumeration : matrices.Nodup ∧ ∀ m : Matrix, m ∈ matrices := by
  constructor
  · decide
  · rintro ⟨a,b,c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide

def rows (m n : Matrix) : Bool :=
  bits.all fun i => bits.any fun k => bits.all fun l => bits.any fun j =>
    entry m i j == entry n k l

def columnWins (m : Matrix) : Bool :=
  bits.any fun j => bits.all fun i => entry m i j

def count : Nat × Nat × Nat × Nat :=
  let pairs := matrices.flatMap fun m => matrices.map fun n => (m, n)
  let matched := pairs.filter fun (m, n) => rows m n && rows n m
  let lost := matched.filter fun (m, n) => columnWins m && !columnWins n
  let gained := matched.filter fun (m, n) => !columnWins m && columnWins n
  (pairs.length, matched.length, lost.length, gained.length)

theorem example_entries : ∀ i j : Bool,
    entry (true,false,true,false) i j = value false (step none i j) ∧
    entry (true,false,false,true) i j = value true (step none i j) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem counts : count = (256, 70, 4, 4) := by decide +kernel

/-- info: (256, 70, 4, 4) -/
#guard_msgs in
#eval count

end ATL.Checks.CoalitionMatrices
