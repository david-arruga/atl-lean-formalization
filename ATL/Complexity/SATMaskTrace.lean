import ATL.Complexity.SATMaskCounter

/-! The exact sequence of masks observed before successive increments.
The final increment belongs to the trace even when the width is zero. -/
namespace ATL.Complexity.SATMaskTrace
open Encoding SATChoices SATMaskCounter

inductive Trace : Word → List Word → Bool → Word → Prop where
  | last {w c u} : bump w = (c,u) → Trace w [w] c u
  | more {w v ws c u} : bump w = (false,v) → Trace v ws c u → Trace w (w :: ws) c u

variable {w v u : Word} {ws vs : List Word} {c : Bool}

theorem append (a : Trace w ws false v) (b : Trace v vs c u) :
    Trace w (ws ++ vs) c u := by
  generalize eq : false = f at a
  induction a with
  | last h => rw [← eq] at h; exact .more h b
  | more h _ ih => exact .more h (ih b eq)

theorem lift (b : Bool) (a : Trace w ws c u) :
    Trace (b :: w) (ws.map (b :: ·)) (b && c) ((b ^^ c) :: u) := by
  induction a with
  | last h => exact .last (by simp [bump,h])
  | more h _ ih => exact .more (by simp [bump,h]) ih

def zero (n : Nat) : Word := List.replicate n false

theorem full (n : Nat) : Trace (zero n) (masks n) true (zero n) := by
  induction n with
  | zero => exact .last rfl
  | succ n ih =>
    rw [masks,show zero (n+1) = false :: zero n by simp [zero,List.replicate_succ]]
    exact append (lift false ih) (lift true ih)

theorem first (h : Trace w ws c u) : w ∈ ws := by
  cases h <;> simp

end ATL.Complexity.SATMaskTrace
