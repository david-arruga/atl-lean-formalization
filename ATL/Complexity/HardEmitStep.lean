import ATL.Complexity.HardEmitField

/-! Guarded updates of time and address fields, including both polarities. -/
namespace ATL.Complexity.HardEmitStep
open HardPrefix HardLoop HardNames HardField Encoding ClaimGame
variable {σ : Type} {p n a : Nat} (emit : σ → Bool → σ)
open HardEmitField

def forceBit (g v : σ → σ) (i : Fin p) :=
  pair emit (arrow emit v (step emit (arrow emit g (sym emit i))))
    (arrow emit (inv emit v) (step emit (arrow emit g (inv emit (sym emit i)))))

def tick (f : Field p) (d : Nat) :=
  scan emit (f 0) d fun j =>
    forceBit emit (truth emit (f 0)) (xorBits emit f j false) (f j)

def shift (f : Field p) (d : Nat) (i : Fin p) (t : Branch) :=
  scan emit (f 0) (d+2) fun j =>
    let v := match t with
      | .left => xorBits emit f j false
      | .center => sym emit (f j)
      | .right => xorBits emit f j true
    forceBit emit (sym emit i) v (f j)

def offsets (N : Names n a p) (d : Nat) :=
  many emit (N.tag .center) (enumerate branches) fun t =>
    shift emit N.place d (N.tag t) t

theorem force_ok {g v : σ → σ} {x y : HardLogic.F p} (i : Fin p)
    (hg : Writes emit g x) (hv : Writes emit v y) :
    Writes emit (forceBit emit g v i) (HardStep.force x y i) :=
  conjunction (implies hv (nextAll (implies hg (symbol emit i))))
    (implies (negative hv) (nextAll (implies hg (negative (symbol emit i)))))

theorem tick_ok (f : Field p) (d : Nat) :
    Writes emit (tick emit f d) (HardStep.clock f d) :=
  allRange fun j _ => force_ok emit (f j) (tautology emit (f 0)) (change_ok emit f j false)

theorem shift_ok (f : Field p) (d : Nat) (i : Fin p) (t : Branch) :
    Writes emit (shift emit f d i t) (HardStep.move f d (.atom i) t) := by
  apply allRange
  intro j _
  apply force_ok emit (f j) (symbol emit i)
  cases t
  · exact change_ok emit f j false
  · exact symbol emit (f j)
  · exact change_ok emit f j true

theorem offsets_ok (N : Names n a p) (d : Nat) :
    Writes emit (offsets emit N d) (HardRules.movement N d) :=
  allList fun t _ => shift_ok emit N.place d (N.tag t) t

end ATL.Complexity.HardEmitStep
