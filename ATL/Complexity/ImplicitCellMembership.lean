import ATL.Complexity.ImplicitCellLayers

/-! Total adaptive membership for the original six-tag input language. The output is read at the designated start state. -/
namespace ATL.Complexity.Implicit.Cells
open Encoding ATSPromise ATSRetained.Family

open ATSCell (base slot span state layer remaining iteration bit team region bitRead code
  space unpack earlierChild earlierRound spare cut separate indexValue)
variable {s : Source} {h r : Word} {R : Rule}
  {c : Mask s} {f g : Tree s} {P T : Fin s.states.val → Prop}

theorem Within.cons {b : Bool} {v : Word} (a : Within s (b::v)) : Within s v :=
  Within.drop (u:=[b]) a

theorem Within.right {v : Word} {f : Tree s} (a : Within s (putTree f v)) :
    Within s v := by
  have t := putTree_append f [] v
  rw [List.nil_append] at t
  rw [t] at a
  exact a.drop


theorem computed (a : standard.Stable (wire s) h)
    (f : Tree s) (r : Word) (d : Within s (putTree f r)) :
    Stored s h (putTree f r) (width s) (s.model.Satisfies f.decode) := by
  induction f generalizing r with
  | atom x => exact label a x d (standard.same _ _)
  | neg f ih =>
    exact complement a d (standard.same _ _) (ih _ d.cons.cons.cons)
  | disj f g ih jh =>
    have u : Within s (putTree f (putTree g r)) := d.cons.cons.cons
    exact union a d (standard.same _ _) (ih _ u) (jh _ u.right)
  | next c f ih =>
    have t := step a d (standard.same _ _) (ih r (Within.drop (u:=c.toList) d.cons.cons.cons))
    intro i
    exact (t i).trans (Model.satisfies_next_iff_cpre ..).symm
  | always c f ih =>
    have t := alwaysLayers a d (standard.same _ _)
      (ih _ (Within.drop (u:=c.toList) d.cons.cons.cons)) _ (Nat.le_refl _)
    intro i
    exact (t i).trans (Game.safe_iff_layer ..).symm
  | «until» c f g ih jh =>
    have u : Within s (putTree f (putTree g r)) := Within.drop (u:=c.toList) d.cons.cons.cons
    have t := untilLayers a d (standard.same _ _) (ih _ u) (jh _ u.right) _ (Nat.le_refl _)
    intro i
    exact (t i).trans (Game.reachUntil_iff_layer ..).symm

theorem correct {w h : Word} (a : standard.Stable w h) :
    bit h (span w-1) = true ↔ Wire.Holds w := by
  cases e : Wire.decode w with
  | none => exact iff_of_false (Rule.rejected a e) (by rintro ⟨s,u,_⟩; rw [e] at u; contradiction)
  | some s =>
    have u : w = wire s := (Wire.decode_iff ..).mp e
    subst w
    exact (Rule.last a).trans ((computed a s.formula [] ⟨[],rfl⟩ s.start).trans
      (Wire.on_source s).symm)

theorem membership : InDelta3P Wire.Holds := adaptive standard correct

end ATL.Complexity.Implicit.Cells
