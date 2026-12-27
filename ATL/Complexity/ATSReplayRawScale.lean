import ATL.Complexity.ATSReplayRawStack

/-! One unary multiplication. An inner pass empties and restores
the base stack, depositing its length on the product stack. The
outer pass consumes one token of the multiplier per inner pass. -/
namespace ATL.Complexity.ATSOracleTape.Raw
open Encoding ATSStack
variable {d : Nat} (r : Fin (d+1)) (w u : Word)

def meter (p : Phase) (b c l y f : Nat) : Frame d :=
  atPhase r p {word := w, cert := u, base := b, back := c, left := l, right := y, fuel := f}

theorem push_path (b c l y f : Nat) :
    (program d).Path (meter r w u .push b c l y f) (b+1)
      (meter r w u .pull 0 (c+b) l (y+b) f) := by
  induction b generalizing c y with
  | zero => apply Program.Path.step; apply same; rfl; intro i; cases i <;> rfl
  | succ b ih =>
    rw [show c+(b+1)=c+1+b by omega,show y+(b+1)=y+1+b by omega]
    refine ((Program.Path.step ?_).trans (ih (c+1) (y+1))).mono (by omega)
    apply same; rfl; intro i; cases i <;> rfl

theorem pull_path (b c l y f : Nat) :
    (program d).Path (meter r w u .pull b c l y f) (c+1)
      (meter r w u .scale (b+c) 0 l y f) := by
  induction c generalizing b with
  | zero => apply Program.Path.step; apply same; rfl; intro i; cases i <;> rfl
  | succ c ih =>
    rw [show b+(c+1)=b+1+c by omega]
    refine ((Program.Path.step ?_).trans (ih (b+1))).mono (by omega)
    apply same; rfl; intro i; cases i <;> rfl

def boost (f l : Nat) := if r.val = 0 then f+l else f

theorem scale_step (b l y f : Nat) :
    (program d).tick (meter r w u .scale b 0 (l+1) y f) =
      meter r w u .push b 0 l y (boost r f 1) := by
  apply same
  · rfl
  intro i
  cases i <;> try rfl
  change Op.act (if r.val = 0 then .push true else .stay) (List.replicate f true) =
    List.replicate (boost r f 1) true
  unfold boost
  split <;> rfl

theorem scale_path (b l y f : Nat) :
    (program d).Path (meter r w u .scale b 0 l y f) ((2*b+3)*l+1)
      (meter r w u (if r.val = 0 then .mask else .transfer)
        b 0 0 (y+l*b) (boost r f l)) := by
  induction l generalizing y f with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero,boost,ite_self]
    apply Program.Path.step; apply same; rfl; intro i; cases i <;> rfl
  | succ l ih =>
    have e : boost r f (l+1) = boost r (boost r f 1) l := by
      unfold boost
      split <;> omega
    have t := (Program.Path.step (scale_step r w u b l y f)).trans
      (push_path r w u b 0 l y (boost r f 1))
    rw [Nat.zero_add] at t
    have z := t.trans (pull_path r w u 0 b l (y+b) (boost r f 1))
    rw [Nat.zero_add] at z
    rw [show y+(l+1)*b = y+b+l*b by rw [Nat.succ_mul]; omega,e]
    exact (z.trans (ih (y+b) (boost r f 1))).mono (by rw [Nat.mul_succ]; omega)

theorem transfer_path (b l y f : Nat) :
    (program d).Path (meter r w u .transfer b 0 l y f) (y+1)
      (meter (prev r) w u .scale b 0 (l+y) 0 f) := by
  induction y generalizing l with
  | zero => apply Program.Path.step; apply same; rfl; intro i; cases i <;> rfl
  | succ y ih =>
    rw [show l+(y+1)=l+1+y by omega]
    refine ((Program.Path.step ?_).trans (ih (l+1))).mono (by omega)
    apply same; rfl; intro i; cases i <;> rfl

end ATL.Complexity.ATSOracleTape.Raw
