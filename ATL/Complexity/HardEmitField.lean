import ATL.Complexity.HardLoop

/-! Emit tests by scanning bit indices. The deadline is printed as
d positive literals without computing the exponential horizon. -/
namespace ATL.Complexity.HardEmitField
open HardPrefix HardLoop HardNames HardField Encoding ClaimGame
variable {σ : Type} {p n a : Nat} (emit : σ → Bool → σ)

def lit (i : Fin p) (b : Bool) :=
  if b then sym emit i else inv emit (sym emit i)

def fill (f : Field p) (d : Nat) (b : Bool) :=
  scan emit (f 0) d fun j => lit emit (f j) b

def matchBits (f : Field p) (d x : Nat) :=
  scan emit (f 0) d fun j => lit emit (f j) (x.testBit j)

def xorBits (f : Field p) (j : Nat) (up : Bool) :=
  let u := sym emit (f j)
  let v := fill emit f j up
  pair emit (arrow emit v (inv emit u)) (arrow emit (inv emit v) u)

theorem literal_ok (i : Fin p) (b : Bool) :
    Writes emit (lit emit i b) (literal i b) := by
  cases b
  · exact negative (symbol emit i)
  · exact symbol emit i

theorem fill_ok (f : Field p) (d : Nat) (b : Bool) :
    Writes emit (fill emit f d b) (uniform f d b) :=
  allRange fun j _ => literal_ok emit (f j) b

theorem match_ok (f : Field p) (d x : Nat) :
    Writes emit (matchBits emit f d x) (equals f d x) :=
  allRange fun j _ => literal_ok emit (f j) (x.testBit j)

theorem deadline (f : Field p) (d : Nat) :
    Writes emit (fill emit f d true) (equals f d (Circular.horizon d)) := by
  apply allRange
  intro j hj
  simp only [Circular.horizon,Nat.testBit_two_pow_sub_one,hj,decide_true]
  exact literal_ok emit (f j) true

theorem change_ok (f : Field p) (j : Nat) (up : Bool) :
    Writes emit (xorBits emit f j up) (change f j up) :=
  conjunction (implies (fill_ok emit f j up) (negative (symbol emit (f j))))
    (implies (negative (fill_ok emit f j up)) (symbol emit (f j)))

end ATL.Complexity.HardEmitField
