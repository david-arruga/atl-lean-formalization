import ATL.Complexity.ATSTree

/-! The three-bit dispatch and child order match readTreeAux.
A failed payload or child stops its enclosing computation.
Each second child starts at the suffix returned by the first. -/
namespace ATL.Complexity.ATSTree
open Encoding Guarded

variable {α : Type}

def tag (r : Result α) : Result α := ⟨r.out,r.cost+12⟩

theorem paid_tag {u : Word} {b : Nat} {r : Result α} {i j k : Bool}
    (h : Paid u b r) (cap : b ≤ 72) : Paid (i :: j :: k :: u) 12 (tag r) := by
  simp only [Paid,tag,List.length_cons] at *
  omega

variable (k p : Nat)

def aux : Nat → Word → Result (InputFormula k p)
  | 0,_ => fail
  | d+1,w => match w with
    | false :: false :: false :: u =>
      tag (after (atom p u) fun a => finish (.atom a))
    | false :: false :: true :: u =>
      tag (after (aux d u) fun f => finish (.neg f))
    | false :: true :: false :: u =>
      tag (after (aux d u) fun f v =>
        after (aux d v) fun g => finish (.disj f g))
    | false :: true :: true :: u =>
      tag (after (mask k u) fun c v =>
        after (aux d v) fun f => finish (.next c f))
    | true :: false :: false :: u =>
      tag (after (mask k u) fun c v =>
        after (aux d v) fun f => finish (.always c f))
    | true :: false :: true :: u =>
      tag (after (mask k u) fun c v =>
        after (aux d v) fun f z =>
        after (aux d z) fun g => finish (.until c f g))
    | _ => fail

theorem aux_out (d : Nat) (w : Word) :
    (aux k p d w).out = readTreeAux k p d w := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    unfold aux readTreeAux
    split <;> simp only [tag,after_out,ih,atom,mask,finish,fail] <;> rfl

theorem aux_paid (d : Nat) (w : Word) : Paid w 12 (aux k p d w) := by
  induction d generalizing w with
  | zero => exact paid_fail _
  | succ d ih =>
    unfold aux
    split
    · exact paid_tag (paid_after (paid_atom ..) fun _ _ => paid_finish ..) (by decide)
    · exact paid_tag (paid_after (ih _) fun _ _ => paid_finish ..) (by decide)
    · exact paid_tag (paid_after (ih _) fun _ _ => paid_after (ih _)
        fun _ _ => paid_finish ..) (by decide)
    · exact paid_tag (paid_after (paid_mask ..) fun _ _ => paid_after (ih _)
        fun _ _ => paid_finish ..) (by decide)
    · exact paid_tag (paid_after (paid_mask ..) fun _ _ => paid_after (ih _)
        fun _ _ => paid_finish ..) (by decide)
    · exact paid_tag (paid_after (paid_mask ..) fun _ _ => paid_after (ih _)
        fun _ _ => paid_after (ih _) fun _ _ => paid_finish ..) (by decide)
    · exact paid_fail _

end ATL.Complexity.ATSTree
