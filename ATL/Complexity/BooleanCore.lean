import ATL.Complexity.StackDisj
import ATL.Complexity.StackCriterion

/-! The two Boolean branches are concrete. The other four branches and
the final readout are explicit, uniform obligations. -/
namespace ATL.Complexity.BooleanCore
open Encoding Instructions OperatorSwitch StackDriver StackCriterion

structure Remaining where
  atom : Body
  next : Body
  always : Body
  reach : Body

def table (d : Remaining) : Table :=
  ⟨d.atom,⟨_,MarkedNeg.machine⟩,⟨_,StackDisj.handler⟩,d.next,d.always,d.reach⟩

structure Cases (d : Remaining) (x : GameInput) (b : Nat) : Prop where
  atom : ∀ a, Handles d.atom.tm x (.atom a) b
  next : ∀ c, Handles d.next.tm x (.next c) b
  always : ∀ c, Handles d.always.tm x (.always c) b
  reach : ∀ c, Handles d.reach.tm x (.until c) b

theorem mono {n : Nat} {M : Machine n 21} {x : GameInput} {o : Op x.players.val x.atoms.val}
    {a b : Nat} (h : Handles M x o a) (le : a ≤ b) : Handles M x o b := by
  intro i m r e st out room g
  obtain ⟨t,l,p⟩ := h i m r e st out room g
  exact ⟨t,Nat.le_trans l le,p⟩

theorem localSteps {d : Remaining} {x : GameInput} {b : Nat} (h : Cases d x b) :
    Local (OperatorSwitch.machine (table d)) x (b+StackDisj.cost (encodeGame x).length+6) := by
  intro o
  apply OperatorSwitch.handler
  cases o with
  | atom a => exact mono (h.atom a) (Nat.le_add_right ..)
  | neg => exact mono (MarkedNeg.handles x) (by unfold MarkedNeg.cost StackDisj.cost; omega)
  | disj => exact mono (StackDisj.handles x) (Nat.le_add_left ..)
  | next c => exact mono (h.next c) (Nat.le_add_right ..)
  | always c => exact mono (h.always c) (Nat.le_add_right ..)
  | «until» c => exact mono (h.reach c) (Nat.le_add_right ..)

theorem bound (n c d : Nat) :
    c*(n+2)^d + StackDisj.cost n + 6 ≤ (c+10)*(n+2)^(2+d) := by
  have a : (n+2)^d ≤ (n+2)^(2+d) := Nat.pow_le_pow_right (by omega) (by omega)
  have b : (n+2)^2 ≤ (n+2)^(2+d) := Nat.pow_le_pow_right (by omega) (by omega)
  have h := Nat.mul_le_mul_left c a
  rw [Nat.add_mul]
  unfold StackDisj.cost
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm n 2,
    Nat.mul_comm n 2,Nat.mul_comm n 3] at b ⊢
  omega

theorem sufficient {d : Remaining} {m : Nat} {R : Machine m 21} (c e : Nat)
    (ops : ∀ x, Cases d x (c*((encodeGame x).length+2)^e))
    (readout : ∀ x, Readout R x (c*((encodeGame x).length+2)^e)) :
    InP CanonicalDecision.target := by
  refine StackCriterion.sufficient (M := OperatorSwitch.machine (table d)) (R := R)
    (c+10) (2+e) (fun x o => mono (localSteps (ops x) o) (bound ..)) ?_
  intro x r
  obtain ⟨t,l,y⟩ := readout x r
  have cap := bound (encodeGame x).length c e
  exact ⟨t,by omega,y⟩

end ATL.Complexity.BooleanCore
